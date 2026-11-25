import os
import csv
import json
import math
import queue
import sqlite3
import sys
import threading
import traceback
from pathlib import Path
from datetime import datetime
import tkinter as tk
from tkinter import ttk, filedialog, messagebox, simpledialog

import pandas as pd
import numpy as np
from PIL import Image, ImageTk, ImageOps, ImageDraw, ImageFont

import shutil


# for icon path

def resource_path(relative_path):
    if getattr(sys, 'frozen', False):
        base_path = sys._MEIPASS
    else:
        base_path = os.path.dirname(os.path.abspath(__file__))

    return os.path.join(base_path, relative_path)




APP_NAME = "FlowCAM Analyzer"
MAX_CACHE = 2500
MAX_COLLAGE_CACHE = 40
MAX_ITEMS_PER_PAGE = 3000  # Safety cap to prevent Tkinter memory crashes on high zoom-out



class FlowCamAnalyzer(tk.Tk):
    def __init__(self):
        super().__init__()

        self.iconbitmap(resource_path("flowcam_icon.ico"))   # for icon setting

        self.title(APP_NAME)
        self.geometry("1550x920")
        self.minsize(1100, 700)

        self.project_folder = None
        self.ctx = {}
        self.df = pd.DataFrame()
        self.filtered = pd.DataFrame()
        self.photo_refs = {}
        self.selected_ids = set()
        
        self.image_cache = {}
        self.collage_cache = {}
        self.collage_index = {}
        self.page_rows_cache = {}
        
        self.zoom_var = tk.DoubleVar(value=1.0)
        self.current_page_idx = 0
        self.total_pages = 1
        self.page_starts = [0]
        
        self.worker_queue = queue.Queue()
        self._total_classified = 0
        self._total_unclassified = 0
        
        self.last_selected_pid = None
        self.undo_stack = []
        self.redo_stack = []
        self.species_library = []
        self.species_library_path = tk.StringVar(value=str(self.default_species_library_path()))
        
        # Filters
        self.sort_var = tk.StringVar(value="Particle_ID")
        self.desc_var = tk.BooleanVar(value=False)
        self.show_unclassified_only = tk.BooleanVar(value=True)
        self.show_classified_only = tk.BooleanVar(value=False)
        self.show_selected_only = tk.BooleanVar(value=False)
        self.search_var = tk.StringVar()
        self.status_var = tk.StringVar(value="Open a FlowCam sample folder (.ctx + .lst).")

        self._build_ui()
        self.load_species_library(self.species_library_path.get(), create_if_missing=True)
        
        # Binds
        self.bind_all("<Control-z>", lambda e: self.undo())
        self.bind_all("<Control-y>", lambda e: self.redo())
        self.bind_all("<Control-a>", self.select_all_visible)
        self.bind_all("<Control-A>", self.select_all_filtered)
        self.bind_all("<Control-MouseWheel>", self._on_ctrl_mousewheel)
        self.protocol("WM_DELETE_WINDOW", self.safe_exit)
        
        self.after(100, self._poll_worker_queue)

    def report_callback_exception(self, exc, val, tb):
        error = "".join(traceback.format_exception(exc, val, tb))
        try:
            base = Path(sys.executable).resolve().parent if getattr(sys, "frozen", False) else Path(__file__).resolve().parent
            log_path = base / "FlowCam_Analyzer_error.log"
            log_path.write_text(error, encoding="utf-8")
        except Exception:
            pass
        self.status_var.set("An error occurred. Auto-saving...")
        self.save_project(prompt=False)
        messagebox.showerror("FlowCam Analyzer Error", f"An error occurred. Attempted auto-save.\n\n{val}")

    @staticmethod
    def app_base_folder():
        if getattr(sys, "frozen", False):
            return Path(sys.executable).resolve().parent
        return Path(__file__).resolve().parent

    @classmethod
    def default_species_library_path(cls):
        app_data = Path(os.getenv("APPDATA", str(Path.home()))) / "FlowCAM Analyzer"
        app_data.mkdir(parents=True, exist_ok=True)

        user_library = app_data / "species_library.txt"
        bundled_library = Path(resource_path("species_library.txt"))

        # Copy the bundled library only on first launch
        if not user_library.exists() and bundled_library.is_file():
            shutil.copy2(bundled_library, user_library)

        return user_library


    def safe_exit(self):
        if not self.df.empty:
            self.save_project(prompt=False)
        self.destroy()

    # ---------- Zoom & Page Layout Logic ----------
    def zoom_in(self):
        self.zoom_var.set(min(3.0, round(self.zoom_var.get() + 0.1, 2)))
        self._handle_resize_or_zoom()

    def zoom_out(self):
        self.zoom_var.set(max(0.3, round(self.zoom_var.get() - 0.1, 2)))
        self._handle_resize_or_zoom()

    def _on_ctrl_mousewheel(self, event):
        delta = 1 if event.delta > 0 else -1
        new_zoom = max(0.3, min(3.0, round(self.zoom_var.get() + delta * 0.1, 2)))
        self.zoom_var.set(new_zoom)
        self._handle_resize_or_zoom()

    def _handle_resize_or_zoom(self):
        self._recompute_pages()
        self._render_page()

    # ---------- Filter Toggles ----------
    def _on_toggle_unclassified(self):
        if self.show_unclassified_only.get():
            self.show_classified_only.set(False)
            self.show_selected_only.set(False)
        self.trigger_new_search(reset_page=True)

    def _on_toggle_classified(self):
        if self.show_classified_only.get():
            self.show_unclassified_only.set(False)
            self.show_selected_only.set(False)
        self.trigger_new_search(reset_page=True)

    def _on_toggle_selected(self):
        if self.show_selected_only.get():
            self.show_unclassified_only.set(False)
            self.show_classified_only.set(False)
        self.trigger_new_search(reset_page=True)

    # ---------- UI ----------
    def _build_ui(self):
        top = ttk.Frame(self, padding=8)
        top.pack(fill="x")

        ttk.Button(top, text="Open Sample", command=self.open_sample).pack(side="left", padx=3)
        ttk.Button(top, text="Save Project", command=self.save_project).pack(side="left", padx=3)
        ttk.Button(top, text="Load Project", command=self.load_project).pack(side="left", padx=3)
        ttk.Separator(top, orient="vertical").pack(side="left", fill="y", padx=8)
        ttk.Button(top, text="Undo", command=self.undo).pack(side="left", padx=3)
        ttk.Button(top, text="Redo", command=self.redo).pack(side="left", padx=3)
        ttk.Separator(top, orient="vertical").pack(side="left", fill="y", padx=8)
        ttk.Button(top, text="Select All Visible", command=self.select_all_visible).pack(side="left", padx=3)
        ttk.Button(top, text="Clear Selection", command=self.clear_selection).pack(side="left", padx=3)
        ttk.Separator(top, orient="vertical").pack(side="left", fill="y", padx=8)
        ttk.Button(top, text="Export CSV", command=self.export_csv).pack(side="left", padx=3)
        ttk.Button(top, text="Save Selected Images", command=self.save_selected_images).pack(side="left", padx=3)
        ttk.Separator(top, orient="vertical").pack(side="left", fill="y", padx=8)
        ttk.Button(top, text="Sort Similar", command=self.sort_similar_particles).pack(side="left", padx=3)

        controls = ttk.LabelFrame(self, text="Global Database & Filters", padding=6)
        controls.pack(fill="x", padx=8, pady=(0, 4))

        ttk.Label(controls, text="Sort:").grid(row=0, column=0, sticky="w")
        self.sort_combo = ttk.Combobox(controls, textvariable=self.sort_var, state="readonly", width=15)
        self.sort_combo.grid(row=0, column=1, padx=(2, 6))
        self.sort_combo.bind("<<ComboboxSelected>>", lambda e: self.trigger_new_search(reset_page=True))

        ttk.Checkbutton(controls, text="Desc", variable=self.desc_var,
                        command=lambda: self.trigger_new_search(reset_page=True)).grid(row=0, column=2, padx=(0, 4))
        
        ttk.Checkbutton(controls, text="Unclassified", variable=self.show_unclassified_only,
                        command=self._on_toggle_unclassified).grid(row=0, column=3, padx=(0, 4))

        ttk.Checkbutton(controls, text="Classified", variable=self.show_classified_only,
                        command=self._on_toggle_classified).grid(row=0, column=4, padx=(0, 4))
                        
        ttk.Checkbutton(controls, text="Selected", variable=self.show_selected_only,
                        command=self._on_toggle_selected).grid(row=0, column=5, padx=(0, 4))

        ttk.Label(controls, text="Search ID:").grid(row=0, column=6, sticky="w", padx=(8, 2))
        search = ttk.Entry(controls, textvariable=self.search_var, width=10)
        search.grid(row=0, column=7, padx=(0, 10))
        search.bind("<KeyRelease>", self._on_search_key)

        ttk.Separator(controls, orient="vertical").grid(row=0, column=8, sticky="ns", padx=4)

        ttk.Button(controls, text="Add Spp", command=self.add_species_dialog).grid(row=0, column=9, padx=2)
        ttk.Button(controls, text="Edit Spp", command=self.edit_species_library).grid(row=0, column=10, padx=2)

        view_ctrl = ttk.Frame(self)
        view_ctrl.pack(fill="x", padx=12, pady=(2, 4))
        
        self.stats_label = ttk.Label(view_ctrl, text="No sample loaded")
        self.stats_label.pack(side="left")
        
        zoom_frame = ttk.Frame(view_ctrl)
        zoom_frame.pack(side="left", padx=(30, 5))
        ttk.Label(zoom_frame, text="Zoom Gallery:").pack(side="left", padx=(0, 4))
        ttk.Button(zoom_frame, text="-", width=2, command=self.zoom_out).pack(side="left")
        
        zoom_scale = ttk.Scale(zoom_frame, from_=0.3, to=3.0, variable=self.zoom_var)
        zoom_scale.pack(side="left", fill="x", padx=4)
        zoom_scale.bind("<ButtonRelease-1>", lambda e: self._handle_resize_or_zoom())
        
        ttk.Button(zoom_frame, text="+", width=2, command=self.zoom_in).pack(side="left")
        ttk.Label(zoom_frame, text="(Ctrl + Scroll)", font=("Segoe UI", 8)).pack(side="left", padx=(6, 0))

        self.selection_label = ttk.Label(view_ctrl, text="0 selected", font=("Segoe UI", 9, "bold"), foreground="#00ff66")
        self.selection_label.pack(side="right", padx=(20, 0))
        
        ttk.Button(view_ctrl, text="Next >", command=self.next_page).pack(side="right", padx=(2, 0))
        self.page_label = ttk.Label(view_ctrl, text="Page 1 of 1")
        self.page_label.pack(side="right", padx=10)
        ttk.Button(view_ctrl, text="< Prev", command=self.prev_page).pack(side="right", padx=(0, 2))
        ttk.Button(view_ctrl, text="Go to Page", command=self.go_to_page).pack(side="right", padx=(0, 10))

        gallery_frame = tk.Frame(self, bg="black")
        gallery_frame.pack(fill="both", expand=True, padx=8, pady=(0, 8))

        self.canvas = tk.Canvas(gallery_frame, highlightthickness=0, bg="black")
        self.canvas.pack(side="left", fill="both", expand=True)

        self.canvas.bind("<Configure>", self._on_canvas_configure)
        self.canvas.bind("<Button-1>", self._on_canvas_click)
        self.canvas.bind("<Double-Button-1>", self._on_canvas_double_click)
        self.canvas.bind("<Button-3>", self._on_canvas_right_click)

        self.status = ttk.Label(self, textvariable=self.status_var, relief="sunken", anchor="w")
        self.status.pack(fill="x", side="bottom")

    def _on_search_key(self, event):
        if hasattr(self, 'search_after_id') and self.search_after_id:
            self.after_cancel(self.search_after_id)
        self.search_after_id = self.after(300, lambda: self.trigger_new_search(reset_page=True))

    def _on_canvas_configure(self, event):
        if not hasattr(self, '_last_cw'): self._last_cw = 0
        if not hasattr(self, '_last_ch'): self._last_ch = 0
        
        if abs(event.width - self._last_cw) > 20 or abs(event.height - self._last_ch) > 20:
            self._last_cw = event.width
            self._last_ch = event.height
            if hasattr(self, "filtered") and not self.filtered.empty:
                if hasattr(self, 'resize_after_id') and self.resize_after_id:
                    self.after_cancel(self.resize_after_id)
                self.resize_after_id = self.after(100, self._handle_resize_or_zoom)

    def _get_pid_from_event(self):
        items = self.canvas.find_withtag("current")
        if items:
            tags = self.canvas.gettags(items[0])
            for t in tags:
                if t.startswith("pid_"):
                    return t[4:]
        return None

    def _on_canvas_click(self, event):
        pid = self._get_pid_from_event()
        if pid: self.toggle_selection(pid, event)

    def _on_canvas_double_click(self, event):
        pid = self._get_pid_from_event()
        if pid and pid in self.page_rows_cache:
            self.open_large_preview(self.page_rows_cache[pid])

    def _on_canvas_right_click(self, event):
        pid = self._get_pid_from_event()
        if pid: self.open_particle_library_menu(event, pid)

    def _poll_worker_queue(self):
        try:
            while True:
                msg = self.worker_queue.get_nowait()
                kind = msg[0]
                if kind == "open_complete":
                    _, folder, lst_path, ctx, df, collage_index = msg
                    self._finish_open_sample(folder, lst_path, ctx, df, collage_index)
                elif kind == "project_complete":
                    _, path, payload, df, collage_index = msg
                    self._finish_load_project(path, payload, df, collage_index)
                elif kind == "filter_complete":
                    _, filtered_df, tot_class, tot_unclass = msg
                    self.filtered = filtered_df
                    self._total_classified = tot_class
                    self._total_unclassified = tot_unclass
                    self._handle_resize_or_zoom()
                elif kind == "load_failed":
                    _, title, error = msg
                    self._finish_failed_load(title, error)
                elif kind == "similarity_progress":
                    _, index, total, processed, skipped = msg
                    self.status_var.set(
                        f"Comparing particle images: {index:,}/{total:,} | "
                        f"Compared: {processed:,} | Skipped: {skipped:,}"
                    )
                elif kind == "similarity_complete":
                    _, scores, processed, skipped, error_text = msg
                    self._finish_similarity_sort(scores, processed, skipped, error_text)
        except queue.Empty:
            pass
        if self.winfo_exists():
            self.after(100, self._poll_worker_queue)

    def _set_busy(self, busy, message=None):
        self.configure(cursor="watch" if busy else "")
        if message: self.status_var.set(message)
        self.update_idletasks()

    def _start_worker(self, target):
        threading.Thread(target=target, daemon=True).start()

    def open_sample(self):
        folder = filedialog.askdirectory(title="Select folder containing FlowCam files")
        if not folder: return
        folder = Path(folder)
        ctx_files = list(folder.glob("*.ctx"))
        lst_files = list(folder.glob("*.lst"))

        if not lst_files:
            messagebox.showerror("FlowCam Analyzer", "No .lst file was found in this folder.")
            return

        lst_path = lst_files[0]
        self.selected_ids.clear()
        self.clear_history()
        self._clear_image_caches()
        self._set_busy(True, f"Loading {lst_path.name}...")

        def worker():
            try:
                ctx = self.parse_ctx(ctx_files[0]) if ctx_files else {}
                df = self.parse_lst(lst_path)
                names = df["collage_file"].dropna().unique().tolist() if "collage_file" in df else []
                collage_index = self.build_collage_index(folder, names)
                self.worker_queue.put(("open_complete", folder, lst_path, ctx, df, collage_index))
            except Exception as e:
                self.worker_queue.put(("load_failed", "Open FlowCam sample failed", str(e)))
        self._start_worker(worker)

    def _finish_open_sample(self, folder, lst_path, ctx, df, collage_index):
        self.project_folder = folder
        self.ctx = ctx
        self.df = df
        self.collage_index = collage_index
        self._clear_image_caches()
        self._prepare_database_columns()
        self.trigger_new_search(reset_page=True)
        self._set_busy(False)
        self.status_var.set(f"Loaded {len(self.df):,} particles from {lst_path.name}.")

    def _finish_failed_load(self, title, error):
        self._set_busy(False)
        self.status_var.set("Load failed.")
        messagebox.showerror(title, error)

    @staticmethod
    def parse_ctx(path):
        sections = {}
        current = None
        for raw in Path(path).read_text(errors="replace").splitlines():
            line = raw.strip()
            if not line: continue
            if line.startswith("[") and line.endswith("]"):
                current = line[1:-1]
                sections[current] = {}
            elif "=" in line and current:
                k, v = line.split("=", 1)
                sections[current][k.strip()] = v.strip()
        return sections

    @staticmethod
    def parse_lst(path):
        lines = Path(path).read_text(errors="replace").splitlines()
        if len(lines) < 4: raise ValueError("The .lst file is too short.")
        n = int(lines[1].split("|")[1])
        fields = [lines[i].split("|", 1)[0] for i in range(2, 2 + n)]
        rows = []
        for line in lines[2+n:]:
            if line.strip():
                vals = line.split("|")
                if len(vals) == len(fields): rows.append(vals)

        df = pd.DataFrame(rows, columns=fields)
        numeric_candidates = [c for c in fields if c not in ("timestamp", "collage_file")]
        for c in numeric_candidates: df[c] = pd.to_numeric(df[c], errors="coerce")

        df.insert(0, "Particle_ID", df["id"].astype("Int64").astype(str))
        df["Species"] = "Unidentified"
        return df

    @staticmethod
    def _clean_file_ref(value):
        if value is None: return ""
        try:
            if pd.isna(value): return ""
        except Exception: pass
        return str(value).strip().strip('"')

    @staticmethod
    def build_collage_index(folder, filenames):
        folder = Path(folder)
        index = {}
        wanted = {}
        for value in filenames:
            ref = FlowCamAnalyzer._clean_file_ref(value)
            if not ref: continue
            name = Path(ref).name
            wanted[ref] = name
            direct = folder / ref
            if direct.exists():
                index[ref] = direct
                index[name] = direct

        missing = {name for ref, name in wanted.items() if ref not in index and name not in index}
        if missing:
            for path in folder.rglob("*"):
                if path.is_file() and path.name in missing:
                    index[path.name] = path
            for ref, name in wanted.items():
                if ref not in index and name in index:
                    index[ref] = index[name]
        return index

    def _clear_image_caches(self):
        for image in list(self.collage_cache.values()):
            try: image.close()
            except Exception: pass
        self.image_cache.clear()
        self.collage_cache.clear()

    def _cache_put(self, cache, key, value, limit, close_evicted=False):
        cache[key] = value
        while len(cache) > limit:
            old_key = next(iter(cache))
            old_value = cache.pop(old_key)
            if close_evicted:
                try: old_value.close()
                except Exception: pass

    def _prepare_database_columns(self):
        if "Species" not in self.df.columns: self.df["Species"] = "Unidentified"
        for c in ["Biovolume_um3", "Surface_Area_um2", "GALD_um", "S_V_Ratio"]:
            if c not in self.df.columns: self.df[c] = pd.NA

        allowed_sort_fields = [
            "Particle_ID", "Species", "length", "width", "raw_area", "abd_area",
            "esd_diameter", "perimeter", "convex_perimeter", "intensity",
            "sum_intensity", "compactness", "elongation", "roughness",
            "edge_gradient", "circle_fit", "feret_max_angle", "Selection_Similarity"
        ]

        self.sort_combo["values"] = [
            c for c in allowed_sort_fields if c in self.df.columns
        ]
        
        if self.sort_var.get() not in self.sort_combo["values"]:
            if "Particle_ID" in self.sort_combo["values"]: 
                self.sort_var.set("Particle_ID")
            elif "length" in self.sort_combo["values"]: 
                self.sort_var.set("length")















    def load_species_library(self, path=None, create_if_missing=False):
        # Always use the default species library file when no path is provided
        if path is None:
            path = self.default_species_library_path()

        path = Path(path)

        # Create an empty library file if it does not exist
        # Do not insert predefined species
        if create_if_missing and not path.exists():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("", encoding="utf-8")

        if not path.exists():
            return

        names = []
        for raw in path.read_text(
            encoding="utf-8", errors="replace"
        ).splitlines():
            name = raw.strip()
            if name and not name.startswith("#") and name.lower() not in [
                n.lower() for n in names
            ]:
                names.append(name)

        names.sort(key=lambda x: x.lower())

        self.species_library = names
        self.species_library_path.set(str(path))


    def edit_species_library(self):
        # Use the default species library file
        path = self.default_species_library_path()

        if not path.exists():
            self.load_species_library(path, create_if_missing=True)

        win = tk.Toplevel(self)
        win.title("Edit Species Library")
        win.geometry("450x450")

        buttons = ttk.Frame(win)
        buttons.pack(fill="x", padx=8, pady=8, side="top")

        def save():
            value = text.get("1.0", "end").strip()

            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(
                value + ("\n" if value else ""),
                encoding="utf-8"
            )

            self.load_species_library(path)
            win.destroy()

        ttk.Button(
            buttons,
            text="Save Changes",
            command=save
        ).pack(side="left")

        text = tk.Text(win, wrap="word")
        scroll = ttk.Scrollbar(
            win,
            orient="vertical",
            command=text.yview
        )

        text.configure(yscrollcommand=scroll.set)

        text.pack(
            side="left",
            fill="both",
            expand=True,
            padx=(8, 0),
            pady=(0, 8)
        )

        scroll.pack(side="right", fill="y", padx=(0, 8))

        text.insert(
            "1.0",
            path.read_text(
                encoding="utf-8",
                errors="replace"
            ) if path.exists() else ""
        )


    def add_species_to_library(self, species):
        species = str(species).strip()

        if not species:
            return False

        # Always use the default species library file
        path = self.default_species_library_path()

        if not path.exists():
            self.load_species_library(path, create_if_missing=True)

        existing = [name.lower() for name in self.species_library]

        if species.lower() not in existing:
            with path.open("a", encoding="utf-8") as f:
                f.write(species + "\n")

            self.load_species_library(path)

        return True


    def add_species_dialog(self, apply_to_selection=False, parent=None):
        win = tk.Toplevel(parent or self)
        win.title("Add New Species")
        win.geometry("380x130")
        win.transient(parent or self)
        win.grab_set()

        ttk.Label(
            win,
            text="Species name:"
        ).pack(anchor="w", padx=10, pady=(10, 2))

        value = tk.StringVar()

        entry = ttk.Entry(win, textvariable=value)
        entry.pack(fill="x", padx=10, pady=(0, 8))

        buttons = ttk.Frame(win)
        buttons.pack(fill="x", padx=10, pady=(0, 10))

        def save():
            species = value.get().strip()

            if not species:
                return

            self.add_species_to_library(species)
            win.destroy()

            if apply_to_selection:
                self.apply_species_name(species)

        ttk.Button(
            buttons,
            text="Cancel",
            command=win.destroy
        ).pack(side="right")

        ttk.Button(
            buttons,
            text="Save",
            command=save
        ).pack(side="right", padx=(0, 6))

        entry.bind("<Return>", lambda e: save())
        entry.focus_set()


    def apply_species_name(self, species):
        if not self.selected_ids:
            messagebox.showinfo(
                "Species Library",
                "Select one or more particles first."
            )
            return

        species_name = str(species).strip()

        if not species_name:
            return

        mask = self.df["Particle_ID"].astype(str).isin(self.selected_ids)
        changed = int(mask.sum())
        ids = self.df.loc[mask, "Particle_ID"].astype(str).tolist()

        before = self.df.loc[
            mask, ["Particle_ID", "Species"]
        ].set_index("Particle_ID").to_dict(orient="index")

        self.df.loc[mask, "Species"] = species_name

        after = self.df.loc[
            mask, ["Particle_ID", "Species"]
        ].set_index("Particle_ID").to_dict(orient="index")

        self.push_history({
            "type": "classification",
            "ids": ids,
            "before": before,
            "after": after
        })

        filtered_mask = self.filtered["Particle_ID"].astype(str).isin(
            self.selected_ids
        )

        self.filtered.loc[filtered_mask, "Species"] = species_name

        if self.show_unclassified_only.get():
            self.filtered = self.filtered[~filtered_mask]
            self._total_classified += changed
            self._total_unclassified -= changed

        elif self.show_classified_only.get() and species_name.lower() in [
            "unidentified", "nan", "none", ""
        ]:
            self.filtered = self.filtered[~filtered_mask]
            self._total_classified -= changed
            self._total_unclassified += changed

        else:
            self._total_classified = self.count_classified_particles(self.df)
            self._total_unclassified = len(self.df) - self._total_classified

        self.selected_ids.clear()
        self.last_selected_pid = None
        self._update_selection_count()

        self._recompute_pages()
        self._render_page()

        threading.Thread(
            target=lambda: self.save_project(prompt=False),
            daemon=True
        ).start()

        self.status_var.set(
            f"Applied species '{species_name}' to {changed:,} particle(s)."
        )











    def go_to_page(self):
        if self.filtered.empty: return
        p = simpledialog.askinteger("Go to Page", f"Enter page number (1 - {self.total_pages}):", minvalue=1, maxvalue=self.total_pages, parent=self)
        if p is not None:
            self.current_page_idx = p - 1
            self._render_page()

    def prev_page(self):
        if self.current_page_idx > 0:
            self.current_page_idx -= 1
            self._render_page()

    def next_page(self):
        if self.current_page_idx + 1 < self.total_pages:
            self.current_page_idx += 1
            self._render_page()

    def trigger_new_search(self, reset_page=True):
        if self.df.empty:
            return

        if reset_page:
            self.current_page_idx = 0

        self.canvas.delete("all")
        self.canvas.create_text(20, 20, text="Filtering & Sorting data in background...", fill="#00ff66", font=("Segoe UI", 12), anchor="nw")
        self.update_idletasks()
        
        params = {
            "show_unclassified": self.show_unclassified_only.get(),
            "show_classified": self.show_classified_only.get(),
            "show_selected": self.show_selected_only.get(),
            "search_q": self.search_var.get().strip().lower(),
            "sort_col": self.sort_var.get(),
            "desc": self.desc_var.get(),
            "selected_ids": self.selected_ids.copy()
        }

        def filter_worker():
            try:
                d = self.df.copy(deep=False)
                total_classified = self.count_classified_particles(d)
                total_unclassified = len(d) - total_classified

                if "Species" in d.columns:
                    species = d["Species"].fillna("").astype(str).str.strip().str.lower()
                    is_unclassified = species.eq("") | species.isin(["unidentified", "nan", "none"])
                    if params["show_unclassified"]:
                        d = d[is_unclassified]
                    elif params["show_classified"]:
                        d = d[~is_unclassified]

                if params["show_selected"]:
                    d = d[d["Particle_ID"].astype(str).isin(params["selected_ids"])]

                if params["search_q"]:
                    d = d[d["Particle_ID"].astype(str).str.lower().str.contains(params["search_q"], na=False)]

                sort_col = params["sort_col"]
                if sort_col not in d.columns: sort_col = "Particle_ID"

                if sort_col == "Particle_ID":
                    d["_num_id"] = pd.to_numeric(d["Particle_ID"], errors="coerce")
                    d = d.sort_values("_num_id", ascending=not params["desc"], kind="stable")
                    d = d.drop(columns=["_num_id"])
                else:
                    try: 
                        d = d.sort_values(sort_col, ascending=not params["desc"], kind="stable")
                    except Exception: 
                        d["_num_id"] = pd.to_numeric(d["Particle_ID"], errors="coerce")
                        d = d.sort_values("_num_id", ascending=not params["desc"], kind="stable")
                        d = d.drop(columns=["_num_id"])
                
                self.worker_queue.put(("filter_complete", d, total_classified, total_unclassified))
            except Exception as e:
                self.worker_queue.put(("load_failed", "Filter Error", str(e)))

        self._start_worker(filter_worker)

    def _recompute_pages(self):
        if self.filtered.empty:
            self.page_starts = [0]
            self.total_pages = 1
            return

        canvas_w = max(10, self.canvas.winfo_width())
        canvas_h = max(10, self.canvas.winfo_height())
        zoom = self.zoom_var.get()
        is_classified_view = self.show_classified_only.get()
        label_h = 18 if is_classified_view else 0

        try:
            widths = pd.to_numeric(self.filtered["image_w"], errors="coerce").fillna(40).values
            heights = pd.to_numeric(self.filtered["image_h"], errors="coerce").fillna(40).values
        except Exception:
            widths = np.full(len(self.filtered), 40)
            heights = np.full(len(self.filtered), 40)

        starts = [0]
        x, y = 0, 0
        row_h = 0
        i = 0
        page_item_count = 0
        total = len(widths)

        while i < total:
            w = max(15, int(widths[i] * zoom)) + 2
            h = max(15, int(heights[i] * zoom)) + 2 + label_h

            if x + w > canvas_w and x > 0:
                x = 0
                y += row_h
                row_h = 0

            # Page break condition: Screen height overflow OR Safety Cap reached
            if (y + h > canvas_h and (x > 0 or y > 0)) or page_item_count >= MAX_ITEMS_PER_PAGE:
                starts.append(i)
                x = 0
                y = 0
                row_h = 0
                page_item_count = 0
                continue 

            x += w
            if h > row_h: row_h = h
            page_item_count += 1
            i += 1

        self.page_starts = starts
        self.total_pages = len(starts)
        if self.current_page_idx >= self.total_pages:
            self.current_page_idx = max(0, self.total_pages - 1)

    def _render_page(self):
        self.canvas.delete("all")
        self.photo_refs.clear()
        self.page_rows_cache.clear()

        if self.filtered.empty:
            self.stats_label.configure(text="0 particles match filters.")
            self.selection_label.configure(text=f"{len(self.selected_ids):,} selected")
            self.page_label.configure(text="Page 1 of 1")
            self.total_pages = 1
            return

        start_idx = self.page_starts[self.current_page_idx]
        if self.current_page_idx + 1 < self.total_pages:
            end_idx = self.page_starts[self.current_page_idx + 1]
        else:
            end_idx = len(self.filtered)
        
        canvas_w = max(10, self.canvas.winfo_width())
        zoom = self.zoom_var.get()
        is_classified_view = self.show_classified_only.get()
        label_height = 18 if is_classified_view else 0
        
        x, y = 0, 0
        max_row_h = 0
        
        for current_idx in range(start_idx, end_idx):
            row = self.filtered.iloc[current_idx]
            pid = str(row["Particle_ID"])
            self.page_rows_cache[pid] = row
            
            img = self.get_particle_image(row)
            if img:
                w = max(1, int(img.width * zoom))
                h = max(1, int(img.height * zoom))
            else:
                w, h = 40, 40

            card_w = w + 2
            card_h = h + 2 + label_height

            if x + card_w > canvas_w and x > 0:
                x = 0
                y += max_row_h
                max_row_h = 0

            selected = pid in self.selected_ids
            color = "#00ff66" if selected else "black"
            
            rect_tags = ("particle", f"pid_{pid}", f"rect_{pid}")
            self.canvas.create_rectangle(x, y, x+card_w, y+card_h, fill=color, outline=color, tags=rect_tags)
            
            if img is not None:
                scaled_img = img.resize((w, h), Image.Resampling.LANCZOS)
                photo = ImageTk.PhotoImage(scaled_img)
                self.photo_refs[pid] = photo
                self.canvas.create_image(x+1, y+1, image=photo, anchor="nw", tags=("particle", f"pid_{pid}"))
            else:
                self.canvas.create_text(x+card_w//2, y+1 + h//2, text="No Img", fill="white", tags=("particle", f"pid_{pid}"))
            
            if is_classified_view:
                species_name = str(row.get("Species", "Unidentified"))
                self.canvas.create_text(
                    x + card_w // 2, 
                    y + h + 6, 
                    text=species_name, 
                    fill="#00ff66" if selected else "white", 
                    font=("Segoe UI", 8, "bold"), 
                    anchor="n", 
                    tags=("particle", f"pid_{pid}")
                )
            
            x += card_w
            max_row_h = max(max_row_h, card_h)

        self.page_label.config(text=f"Page {self.current_page_idx + 1} of {self.total_pages}")
        self.stats_label.configure(
            text=f"Showing items {start_idx + 1} to {end_idx} of {len(self.filtered):,} | "
                 f"Classified: {self._total_classified:,} | Remaining: {self._total_unclassified:,}"
        )
        self._update_selection_count()

    def _update_selection_count(self):
        self.selection_label.configure(text=f"{len(self.selected_ids):,} selected")

    @staticmethod
    def count_classified_particles(df):
        if df.empty or "Species" not in df.columns: return 0
        species = df["Species"].fillna("").astype(str).str.strip()
        return int((species.ne("") & ~species.str.lower().isin(["unidentified", "nan", "none"])).sum())

    @staticmethod
    def _fmt(x):
        try:
            if pd.isna(x): return "-"
            return f"{float(x):.2f}"
        except Exception: return str(x)

    def locate_collage(self, filename):
        ref = self._clean_file_ref(filename)
        if not self.project_folder or not ref: return None
        for key in (ref, Path(ref).name):
            path = self.collage_index.get(key)
            if path and Path(path).exists(): return Path(path)
        direct = self.project_folder / ref
        if direct.exists():
            self.collage_index[ref] = direct
            self.collage_index[Path(ref).name] = direct
            return direct
        return None

    def _get_collage_image(self, path):
        key = str(path)
        if key in self.collage_cache: return self.collage_cache[key]
        with Image.open(path) as src:
            image = src.convert("RGB")
            image.load()
        self._cache_put(self.collage_cache, key, image, MAX_COLLAGE_CACHE, close_evicted=True)
        return image

    def get_particle_image(self, row):
        pid = str(row["Particle_ID"])
        if pid in self.image_cache: return self.image_cache[pid]
        collage = self.locate_collage(row.get("collage_file", ""))
        if collage is None: return None
        try:
            im = self._get_collage_image(collage)
            x, y = int(row["image_x"]), int(row["image_y"])
            w, h = int(row["image_w"]), int(row["image_h"])
            x2, y2 = x + max(1, w), y + max(1, h)
            x, y = max(0, min(x, im.width - 1)), max(0, min(y, im.height - 1))
            x2, y2 = max(x + 1, min(x2, im.width)), max(y + 1, min(y2, im.height))
            crop = im.crop((x, y, x2, y2)).copy()
            self._cache_put(self.image_cache, pid, crop, MAX_CACHE)
            return crop
        except Exception:
            return None

    @staticmethod
    def _particle_visual_feature(image):
        """
        Build a compact, deterministic visual descriptor from a particle crop.
        It combines normalized grayscale appearance, image gradients, and RGB
        histograms. It is a similarity descriptor, not a taxonomic classifier.
        """
        if image is None:
            raise ValueError("Particle image is unavailable.")

        rgb = image.convert("RGB")
        if rgb.width < 2 or rgb.height < 2:
            raise ValueError("Particle image is too small.")

        # Standardize image dimensions so descriptors can be compared.
        gray = ImageOps.fit(
            rgb.convert("L"), (32, 32), method=Image.Resampling.LANCZOS
        )
        gray_array = np.asarray(gray, dtype=np.float32) / 255.0

        # Center grayscale intensities to emphasize shape/texture rather than
        # absolute brightness, then normalize.
        pixels = gray_array.flatten()
        pixels = pixels - float(pixels.mean())
        pixel_norm = float(np.linalg.norm(pixels))
        if pixel_norm > 1e-12:
            pixels = pixels / pixel_norm

        # Simple horizontal and vertical gradients capture edge structure.
        gx = np.diff(gray_array, axis=1)
        gy = np.diff(gray_array, axis=0)
        gradients = np.concatenate((gx.flatten(), gy.flatten())).astype(np.float32)
        grad_norm = float(np.linalg.norm(gradients))
        if grad_norm > 1e-12:
            gradients = gradients / grad_norm

        # Per-channel color histograms provide coarse color information.
        histograms = []
        for channel in rgb.split():
            hist = np.asarray(
                channel.histogram(), dtype=np.float32
            ).reshape(16, 16).sum(axis=1)
            hist_sum = float(hist.sum())
            if hist_sum > 0:
                hist /= hist_sum
            histograms.append(hist)

        color_features = np.concatenate(histograms)
        feature = np.concatenate((pixels, gradients, color_features)).astype(np.float32)
        norm = float(np.linalg.norm(feature))
        if norm <= 1e-12:
            raise ValueError("Could not calculate usable visual features.")
        return feature / norm

    def sort_similar_particles(self):
        """
        Select at least two particles as visual examples, then rank all
        particles by cosine similarity to the mean feature of those examples.
        No species names are assigned automatically.
        """
        if self.df.empty:
            messagebox.showinfo("Sort Similar", "Open a FlowCam sample first.")
            return

        if len(self.selected_ids) < 2:
            messagebox.showinfo(
                "Sort Similar",
                "Select at least TWO example particles in the gallery, "
                "then click Sort Similar."
            )
            return

        selected_ids = set(map(str, self.selected_ids))
        records = self.df.to_dict(orient="records")
        seed_records = [
            record for record in records
            if str(record.get("Particle_ID")) in selected_ids
        ]

        if len(seed_records) < 2:
            messagebox.showwarning(
                "Sort Similar",
                "At least two selected particles must belong to the loaded sample."
            )
            return

        self._set_busy(
            True,
            f"Preparing visual similarity search using {len(seed_records):,} selected examples..."
        )

        def worker():
            scores = {}
            processed = 0
            skipped = 0
            error_text = ""

            try:
                seed_features = []
                for record in seed_records:
                    image = self.get_particle_image(pd.Series(record))
                    if image is not None:
                        seed_features.append(self._particle_visual_feature(image))

                if len(seed_features) < 2:
                    raise RuntimeError(
                        "Could not read at least two selected particle images. "
                        "Check that the original FlowCam collage images are available."
                    )

                reference = np.mean(np.stack(seed_features), axis=0)
                reference_norm = float(np.linalg.norm(reference))
                if reference_norm <= 1e-12:
                    raise RuntimeError(
                        "The selected example images have no usable visual features."
                    )
                reference = reference / reference_norm

                seed_id_set = {
                    str(record.get("Particle_ID")) for record in seed_records
                }

                total = len(records)
                for index, record in enumerate(records, 1):
                    pid = str(record.get("Particle_ID"))
                    try:
                        if pid in seed_id_set:
                            scores[pid] = 1.0
                            processed += 1
                        else:
                            image = self.get_particle_image(pd.Series(record))
                            if image is None:
                                skipped += 1
                            else:
                                feature = self._particle_visual_feature(image)
                                score = float(np.dot(feature, reference))
                                scores[pid] = max(-1.0, min(1.0, score))
                                processed += 1
                    except Exception:
                        skipped += 1

                    if index % 50 == 0 or index == total:
                        self.worker_queue.put((
                            "similarity_progress",
                            index,
                            total,
                            processed,
                            skipped
                        ))

            except Exception:
                error_text = traceback.format_exc()

            self.worker_queue.put((
                "similarity_complete",
                scores,
                processed,
                skipped,
                error_text
            ))

        self._start_worker(worker)

    def _finish_similarity_sort(self, scores, processed, skipped, error_text):
        """Store scores and refresh the gallery in descending similarity order."""
        self._set_busy(False)

        if error_text:
            self.status_var.set("Visual similarity sorting failed.")
            messagebox.showerror("Sort Similar - Error", error_text)
            return

        if not scores:
            messagebox.showwarning(
                "Sort Similar",
                "No particle images could be compared. Check the collage image files."
            )
            return

        if "Selection_Similarity" not in self.df.columns:
            self.df["Selection_Similarity"] = pd.NA

        self.df["Selection_Similarity"] = pd.to_numeric(
            self.df["Particle_ID"].astype(str).map(scores),
            errors="coerce"
        )

        # Use the existing filter/sort pipeline so the gallery and pagination
        # remain consistent with the rest of the application.
        current_sort_values = list(self.sort_combo.cget("values"))
        if "Selection_Similarity" not in current_sort_values:
            current_sort_values.append("Selection_Similarity")
            self.sort_combo.configure(values=current_sort_values)

        self.sort_var.set("Selection_Similarity")
        self.desc_var.set(True)
        self.trigger_new_search(reset_page=True)

        self.status_var.set(
            f"Similarity ranking complete: {processed:,} particles compared, "
            f"{skipped:,} skipped. Highest similarity first."
        )

    def toggle_selection(self, pid, event=None):
        if event is not None and (event.state & 0x0001) and self.last_selected_pid:
            self.select_range_to(pid)
            return
        if pid in self.selected_ids:
            self.selected_ids.remove(pid)
            self._paint_particle_card(pid, False)
        else:
            self.selected_ids.add(pid)
            self._paint_particle_card(pid, True)
        self.last_selected_pid = pid
        self._update_selection_count()
        
    def _paint_particle_card(self, pid, selected):
        color = "#00ff66" if selected else "black"
        self.canvas.itemconfig(f"rect_{pid}", fill=color, outline=color)

    def select_range_to(self, pid):
        visible_ids = list(self.page_rows_cache.keys())
        try:
            start, end = visible_ids.index(self.last_selected_pid), visible_ids.index(pid)
        except ValueError:
            self.toggle_selection(pid)
            return
        if start > end: start, end = end, start
        for selected_pid in visible_ids[start:end + 1]:
            self.selected_ids.add(selected_pid)
            self._paint_particle_card(selected_pid, True)
        self.last_selected_pid = pid
        self._update_selection_count()

    def open_particle_library_menu(self, event, pid):
        if pid not in self.selected_ids:
            self.selected_ids.add(pid)
            self.last_selected_pid = pid
            self._paint_particle_card(pid, True)
            self._update_selection_count()

        win = tk.Toplevel(self)
        win.title("Apply Species")
        win.geometry(f"340x405+{event.x_root}+{event.y_root}")
        win.transient(self)
        ttk.Label(win, text=f"Apply library species to {len(self.selected_ids):,} selected particle(s)").pack(anchor="w", padx=8, pady=(8, 4))
        frame = ttk.Frame(win)
        frame.pack(fill="both", expand=True, padx=8, pady=4)
        box = tk.Listbox(frame, exportselection=False)
        scroll = ttk.Scrollbar(frame, orient="vertical", command=box.yview)
        box.configure(yscrollcommand=scroll.set)
        box.pack(side="left", fill="both", expand=True)
        scroll.pack(side="right", fill="y")
        for name in self.species_library: box.insert("end", name)

        def apply_from_popup(event=None):
            sel = box.curselection()
            if not sel: return
            species = box.get(sel[0]).strip()
            win.destroy()
            self.apply_species_name(species)

        box.bind("<Double-Button-1>", apply_from_popup)
        box.bind("<Button-3>", apply_from_popup)
        ttk.Button(win, text="Add New Species + Apply", command=lambda: self.add_species_dialog(apply_to_selection=True, parent=win)).pack(fill="x", padx=8, pady=(4, 0))
        ttk.Button(win, text="Apply Species", command=apply_from_popup).pack(fill="x", padx=8, pady=(4, 8))

    def select_all_visible(self, event=None):
        for pid in self.page_rows_cache:
            self.selected_ids.add(pid)
            self._paint_particle_card(pid, True)
        self._update_selection_count()

    def select_all_filtered(self, event=None):
        if self.filtered.empty: return
        for pid in self.filtered["Particle_ID"].astype(str):
            self.selected_ids.add(pid)
        for pid in self.page_rows_cache:
            self._paint_particle_card(pid, True)
        self._update_selection_count()

    def clear_selection(self):
        self.selected_ids.clear()
        self.last_selected_pid = None
        for pid in self.page_rows_cache:
            self._paint_particle_card(pid, False)
        self._update_selection_count()

    @staticmethod
    def measurement_text(row):
        preferred = [
            "Particle_ID", "Species", "Confidence", "collage_file", "image_x", "image_y", "image_w", "image_h",
            "length", "width", "raw_area", "raw_feret_max", "raw_feret_min", "raw_feret_mean", "raw_perimeter", 
            "abd_area", "abd_diameter", "esd_diameter", "perimeter", "convex_perimeter", "intensity",
            "sigma_intensity", "sum_intensity", "compactness", "elongation", "roughness", "edge_gradient", 
            "circle_fit", "avg_red", "avg_green", "avg_blue", "cal_const", "fringe_size", "ppc", "src_image", "cal_image", "camera"
        ]
        return "\n".join([f"{c}: {row[c]}" for c in preferred if c in row.index])

    def open_large_preview(self, row):
        img = self.get_particle_image(row)
        if img is None: return
        win = tk.Toplevel(self)
        win.title(f"Particle {row['Particle_ID']} Properties")
        win.geometry("900x700")
        paned = ttk.PanedWindow(win, orient="horizontal")
        paned.pack(fill="both", expand=True, padx=10, pady=10)
        img_frame = ttk.Frame(paned)
        paned.add(img_frame, weight=3)
        p = ImageOps.contain(img, (600, 600))
        photo = ImageTk.PhotoImage(p)
        lab = tk.Label(img_frame, image=photo)
        lab.image = photo
        lab.pack(expand=True)
        text_frame = ttk.Frame(paned)
        paned.add(text_frame, weight=1)
        ttk.Label(text_frame, text="Particle Properties:", font=("Segoe UI", 10, "bold")).pack(anchor="w", pady=(0, 5))
        txt_scroll = ttk.Scrollbar(text_frame, orient="vertical")
        txt = tk.Text(text_frame, wrap="none", font=("Consolas", 10), yscrollcommand=txt_scroll.set)
        txt_scroll.config(command=txt.yview)
        txt.pack(side="left", fill="both", expand=True)
        txt_scroll.pack(side="right", fill="y")
        txt.insert("1.0", self.measurement_text(row))
        txt.configure(state="disabled")

    def clear_history(self):
        self.undo_stack.clear()
        self.redo_stack.clear()

    def push_history(self, action):
        self.undo_stack.append(action)
        self.redo_stack.clear()
        if len(self.undo_stack) > 100: self.undo_stack.pop(0)

    def _apply_snapshot_fast(self, snapshot):
        if not snapshot: return
        id_series = self.df["Particle_ID"].astype(str)
        
        for pid, values in snapshot.items():
            mask = id_series == str(pid)
            for col, value in values.items():
                if col not in self.df.columns: self.df[col] = pd.NA
                self.df.loc[mask, col] = value
                
                filt_mask = self.filtered["Particle_ID"].astype(str) == str(pid)
                if filt_mask.any():
                    self.filtered.loc[filt_mask, col] = value
        
        if self.show_unclassified_only.get() or self.show_classified_only.get():
            species = self.filtered["Species"].fillna("").astype(str).str.strip().str.lower()
            is_unclassified = species.eq("") | species.isin(["unidentified", "nan", "none"])
            
            if self.show_unclassified_only.get():
                self.filtered = self.filtered[is_unclassified]
            elif self.show_classified_only.get():
                self.filtered = self.filtered[~is_unclassified]

        self._total_classified = self.count_classified_particles(self.df)
        self._total_unclassified = len(self.df) - self._total_classified
        
        self._recompute_pages()
        self._render_page()
        threading.Thread(target=lambda: self.save_project(prompt=False), daemon=True).start()

    def undo(self):
        if not self.undo_stack: return
        action = self.undo_stack.pop()
        self._apply_snapshot_fast(action["before"])
        self.redo_stack.append(action)
        self.selected_ids = set(action["ids"])
        self.last_selected_pid = next(iter(self.selected_ids), None)
        self._render_page()
        self.status_var.set("Undo: restored classification.")

    def redo(self):
        if not self.redo_stack: return
        action = self.redo_stack.pop()
        self._apply_snapshot_fast(action["after"])
        self.undo_stack.append(action)
        self.selected_ids.clear()
        self.last_selected_pid = None
        self._render_page()
        self.status_var.set("Redo: applied classification.")

    def save_project(self, prompt=True):
        if self.df.empty:
            if prompt: messagebox.showinfo("Save Project", "Open a FlowCam sample first.")
            return

        if prompt:
            path = filedialog.asksaveasfilename(title="Save project", defaultextension=".fcproj", filetypes=[("FlowCam project", "*.fcproj")])
            if not path: return
        else:
            if self.project_folder: 
                path = self.project_folder / "FlowCam_Analyzer_Autosave.fcproj"
            else: 
                return 

        lib_path = self.species_library_path.get()
        cols = self.df.columns.tolist()
        
        def write_file():
            try:
                payload = {
                    "version": 2,
                    "saved_at": datetime.now().isoformat(),
                    "project_folder": str(self.project_folder) if self.project_folder else "",
                    "species_library_path": lib_path,
                    "columns": cols,
                    "records": self.df.to_dict(orient="records")
                }
                Path(path).write_text(json.dumps(payload, default=str, ensure_ascii=False), encoding="utf-8")
                if prompt: 
                    self.after(0, lambda: self.status_var.set(f"Project saved manually: {path}"))
            except Exception as e:
                pass
                
        if prompt:
            write_file()
        else:
            threading.Thread(target=write_file, daemon=True).start()

    def load_project(self):
        path = filedialog.askopenfilename(title="Load FlowCam Analyzer project", filetypes=[("FlowCam project", "*.fcproj")])
        if not path: return
        self.selected_ids.clear()
        self.clear_history()
        self._clear_image_caches()
        self._set_busy(True, f"Loading project {Path(path).name}...")

        def worker():
            try:
                payload = json.loads(Path(path).read_text(encoding="utf-8"))
                df = pd.DataFrame(payload["records"])
                folder_text = payload.get("project_folder") or ""
                folder = Path(folder_text) if folder_text else None
                names = df["collage_file"].dropna().unique().tolist() if "collage_file" in df else []
                collage_index = self.build_collage_index(folder, names) if folder and folder.exists() else {}
                self.worker_queue.put(("project_complete", path, payload, df, collage_index))
            except Exception as e:
                self.worker_queue.put(("load_failed", "Load Project failed", str(e)))
        self._start_worker(worker)

    def _finish_load_project(self, path, payload, df, collage_index):
        folder_text = payload.get("project_folder") or ""
        self.project_folder = Path(folder_text) if folder_text else None

        library_path = payload.get("species_library_path")
        if library_path and Path(library_path).exists():
            self.load_species_library(library_path)
        else:
            default_path = self.default_species_library_path()
            self.load_species_library(default_path, create_if_missing=True)

        self.df = df
        self.collage_index = collage_index
        self._clear_image_caches()
        self._prepare_database_columns()
        self.trigger_new_search(reset_page=True)
        self._set_busy(False)
        self.status_var.set(f"Project loaded: {len(self.df):,} particles from {Path(path).name}.")

    def build_export_tables(self):
        self._prepare_database_columns()
        df = self.df.copy()
        
        # 1. Standardize Classification Status and Species Name
        df["Species_Name"] = df.get("Species", "Unidentified").fillna("Unidentified").astype(str)
        df.loc[df["Species_Name"].str.strip().eq(""), "Species_Name"] = "Unidentified"
        df["Classification_Status"] = "Classified"
        unclassified = df["Species_Name"].str.strip().str.lower().isin(["", "unidentified", "nan", "none"])
        df.loc[unclassified, "Classification_Status"] = "Unclassified"

        # Safe helper to fetch original columns (in case a sample is missing a specific metric)
        def get_col(col_name):
            return df[col_name] if col_name in df.columns else pd.NA

        # 2. Build the exact requested 'detail' DataFrame matching your Excel format
        detail = pd.DataFrame()
        detail["Particle_ID"] = get_col("Particle_ID")
        detail["Classification_Status"] = df["Classification_Status"]
        detail["Species"] = df["Species_Name"]
        detail["Length"] = get_col("length")
        detail["Width"] = get_col("width")
        detail["Abd_area"] = get_col("abd_area")
        detail["Abd_diameter"] = get_col("abd_diameter")
        detail["Esd_diameter"] = get_col("esd_diameter")
        detail["Perimeter"] = get_col("perimeter")
        
        # Inject dynamic Excel formulas for each row in detail view
        rows = range(2, len(df) + 2)
        detail["Aspect Ratio"] = [f"=E{i}/D{i}" for i in rows]
        detail["ABD volume"] = [f"=PI()/6*G{i}^3" for i in rows]
        
        detail["Intensity"] = get_col("intensity")
        detail["Sigma_intensity"] = get_col("sigma_intensity")
        detail["Elongation"] = get_col("elongation")
        detail["Edge_gradient"] = get_col("edge_gradient")
        detail["Circle_fit"] = get_col("circle_fit")

        # 3. Build the summary DataFrame based on the mapped numeric columns
        # To calculate the summary mean mathematically, we must generate a real numeric volume column first
        numeric_abd_diameter = pd.to_numeric(detail["Abd_diameter"], errors="coerce")
        detail["_numeric_ABD_volume"] = (np.pi / 6.0) * (numeric_abd_diameter ** 3)
        
        numeric_cols = [
            "Length", "Width", "Abd_area", "Abd_diameter", "Esd_diameter",
            "Perimeter", "Intensity", "Sigma_intensity", "Elongation", 
            "Edge_gradient", "Circle_fit", "_numeric_ABD_volume"
        ]
        
        for col in numeric_cols: 
            if col in detail.columns:
                detail[col] = pd.to_numeric(detail[col], errors="coerce")

        classified = detail[detail["Classification_Status"] == "Classified"].copy()
        if classified.empty:
            summary = pd.DataFrame(columns=["Species", "Count"] + [f"Mean_{c}" for c in numeric_cols])
        else:
            summary = classified.groupby("Species", dropna=False).agg(
                Count=("Particle_ID", "count"),
                **{f"Mean_{c}": (c, "mean") for c in numeric_cols},
            ).reset_index()
            summary = summary.sort_values(["Species"], ascending=[True], kind="stable")
            
        # Clean up column names in the summary specifically for ABD volume
        summary = summary.rename(columns={"Mean__numeric_ABD_volume": "Mean_ABD volume"})
        
        # Remove the temporary hidden calculation column from the detail view
        if "_numeric_ABD_volume" in detail.columns:
            detail = detail.drop(columns=["_numeric_ABD_volume"])
            
        return detail, summary

    def export_csv(self):
        if self.df.empty: return
        path = filedialog.asksaveasfilename(defaultextension=".csv", filetypes=[("CSV file", "*.csv")])
        if not path: return
        
        detail, summary = self.build_export_tables()
        
        # Create separate file paths for the detail and summary tables
        base_path = Path(path)
        detail_path = base_path.with_name(f"{base_path.stem}_Particles.csv")
        summary_path = base_path.with_name(f"{base_path.stem}_Summary.csv")
        
        # Export both DataFrames to CSV
        detail.to_csv(detail_path, index=False)
        summary.to_csv(summary_path, index=False)
        
        self.status_var.set(f"CSVs exported: {detail_path.name} & {summary_path.name}")

    def save_selected_images(self):
        if not self.selected_ids:
            messagebox.showinfo("Save Images", "Select one or more particles first.")
            return
            
        out_path = filedialog.asksaveasfilename(title="Save Selection", defaultextension=".png", filetypes=[("PNG Image", "*.png")])
        if not out_path: return

        sub = self.df[self.df["Particle_ID"].astype(str).isin(self.selected_ids)]
        images = []
        for _, row in sub.iterrows():
            img = self.get_particle_image(row)
            if img: images.append((img.convert("RGB"), row))
                
        if not images: return

        padding = 1
        target_canvas_w = min(2000, int(math.sqrt(sum(img.width * img.height for img, _ in images)) * 1.5))
        max_img_w = max(img.width for img, _ in images)
        target_canvas_w = max(target_canvas_w, max_img_w + 10)
        
        positions = []
        cur_x, cur_y, row_h, max_used_w = padding, padding, 0, 0
        
        for img, _ in images:
            if cur_x + img.width + padding > target_canvas_w and cur_x > padding:
                cur_x = padding
                cur_y += row_h + padding
                row_h = 0
            positions.append((cur_x, cur_y))
            cur_x += img.width + padding
            row_h = max(row_h, img.height)
            max_used_w = max(max_used_w, cur_x)
            
        footer_height = 50
        final_w = max_used_w
        final_h = cur_y + row_h + footer_height
        
        canvas = Image.new("RGB", (final_w, final_h), "black")
        for i, (img, _) in enumerate(images):
            canvas.paste(img, positions[i])
            
        draw = ImageDraw.Draw(canvas)
        
        try: px_per_um = images[0][0].width / float(images[0][1]['width']) 
        except Exception: px_per_um = 1.0
            
        scale_um = 100
        if (scale_um * px_per_um) > (final_w / 2): scale_um = 50
        if (scale_um * px_per_um) > (final_w / 2): scale_um = 10
            
        scale_px = int(scale_um * px_per_um)
        start_x = final_w - scale_px - 20
        start_y = final_h - 25
        
        try:
            font = ImageFont.truetype("arial.ttf", 16)
            label_text = f"{scale_um} µm"
            y_offset = 20
        except Exception:
            font = ImageFont.load_default()
            label_text = f"{scale_um} um"
            y_offset = 12
        
        draw.rectangle([start_x, start_y, start_x + scale_px, start_y + 4], fill="white")
        draw.text((start_x, start_y - y_offset), label_text, fill="white", font=font)
        
        canvas.save(out_path, dpi=(300, 300))
        self.status_var.set(f"Saved tightly packed grid to {Path(out_path).name}")
        messagebox.showinfo("Save Images", "Combined image saved successfully.")

    @staticmethod
    def safe_filename(x):
        s = str(x)
        for ch in '<>:"/\\|?*': s = s.replace(ch, "_")
        return s[:80]


if __name__ == "__main__":
    app = FlowCamAnalyzer()
    app.mainloop()