#!/usr/bin/env python3
"""Restore 393 pinned dependencies, three upstream notices and two local adaptations.

Python 3.10+ with the standard library. No compiler, evaluator or build step.
Use --zip to work offline. Only the individually hashed members below are read.
By default this fills gaps under the current directory, leaving every existing
file untouched. Use --verify-only to compare against a populated checkout.
"""
import argparse
from hashlib import sha256
from io import BytesIO
from pathlib import Path, PurePosixPath
from urllib.request import urlopen
from zipfile import ZipFile

REV = "13a5f699f19ba3d0d8a31c215eca3cff9426f656"
URL = "https://codeload.github.com/peilinliu66-dev/number-theory-notes/zip/" + REV
PREFIX = f"number-theory-notes-{REV}/Erdos757/"
OPL = "Lean/OPL/"
LIU = OPL + "Liu757/"
NOTICES = {
    "LICENSE": "b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1",
    "README.md": "140b9c332e1e9ab9ae5270d85e8d6e8165f3629acf59e93d8c45aab8196df4a4",
    "README-OPL.md": "339e64a5e7df5efd66c35a1844f2a093078adc25b43c06b396f416812ee17911",
}
EDITED = {
    LIU + "Imports.lean": "08ab75d98353c8c594bf158107d0383d47190769fe375f45447be2965a616178",
    LIU + "Final.lean": "567133f8f40279d1e9248021c6a38aade0b5d2b92cb2dc1c98fdf66404225dd6",
    LIU + "Q8.lean": "3db26264cca6c9208d03ee17e6fa63c60b9a82e671a5fa72478872f9a4d068e8",
    "Lean/Attach.lean": "e9dafe750c2238fadb8705b26ceff26f58f527a6abde034c17da90fd9839b9a9",
    "corollary/Eight.lean": "d42c0b0dbc061c6ecd6c8d958dc8c201f3868f85922599d6c4ee605bcb67ca45",
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def checked(data, digest, name):
    require(sha256(data).hexdigest() == digest, "SHA-256 mismatch for " + name)
    return data


def assembled(lines, *parts):
    # Line numbers include both endpoints. All numerical ranges refer to the
    # upstream file before any change. Text fragments are project changes.
    return "".join("".join(lines[p[0]-1:p[1]]) if isinstance(p, tuple)
                   else p for p in parts).encode("utf-8")


def adaptations(source):
    def lines(name):
        return source[LIU + name + ".lean"].decode("utf-8").splitlines(keepends=True)

    q = lines("Q8")
    peel = lines("Peel")
    final = lines("Final")
    return {
        # Lean 4.37 changed the real-number import used by this application.
        LIU + "Imports.lean": assembled(
            lines("Imports"), (1, 8), 'public import Mathlib.Data.Real.Basic\n', (10, 26), '\n-- Modified for the descent check. Adjusted one real-number import for Mathlib v4.37.0-rc2.\n'),
        # Retain the two combinatorial results and their supporting lemma.
        LIU + "Final.lean": assembled(
            final, (1, 3), "\n", (5, 20), "\n", (22, 41), (54, 58), '\n-- Modified for the descent check. Retains the two combinatorial results and drops the unrelated real-set application.\n'),
        # Split the abstract Q8Free predicate from the arithmetic application.
        LIU + "Q8.lean": assembled(
            q, (1, 1), 'public import OPL.Liu757.Imports\n', (5, 5), (20, 20), (24, 29), 'end Liu757\n\n-- Modified for the descent check. Retains Q8Free verbatim and drops the real-progression development.\n'),
        "corollary/Eight.lean": assembled(
            q, 'import Progressions\n\n/- Extracted and adapted for private review from Peilin Liu, number-theory-notes\n13a5f699f19ba3d0d8a31c215eca3cff9426f656, Erdos757/OPL/Liu757/Q8.lean.\nReuse the original Q8Free definition in the descent distribution.\nOpen the adapted progression namespace in place of the original import. -/\n', (7, 21), 'open Progression757\n', (29, 553)),
        # Specialise the peeling argument, rename the helper, make the
        # computational checks explicit and append the local development.
        "Lean/Attach.lean": assembled(
            peel, 'import OPL.Liu757.Core\n\nnamespace Descent\nopen Liu757 OpenProblemsLab.HY\n\nnamespace Attach\nvariable {α : Type*} [DecidableEq α] {E : Family α} {e : Finset α} {x : α}\n\n-- Adapted from Peilin Liu, OPL/Liu757/Peel.lean (see the included license).\n', (20, 47), 'lemma new_leaf (h : InQ E) (hl : IsL3 (insert e E))\n', (49, 50), '    f7_iff.mp h.f7 g hi (peel (R:=f7) (by decide +kernel) hi hx hn hc)),\n', (52, 52),
            '    q8_iff.mp h.q8 g hi (peel (R:=q8) (by decide +kernel) hi hx hn hc)),?_⟩\n', (54, 71), ATTACH_MORE),
    }


def reconstruct(stream):
    with ZipFile(stream) as z:
        def member(name, digest):
            info = z.getinfo(PREFIX + name)
            require(info.file_size <= 16 * 1024 * 1024, "Unexpected size " + name)
            return checked(z.read(info), digest, name)

        items = {}
        for line in INDEX.splitlines():
            digest, name = line.split("  ", 1)
            require(name.startswith("OPL/") and name.endswith(".lean") and
                    ".." not in PurePosixPath(name).parts and "\\" not in name,
                    "Unexpected path " + name)
            items["Lean/" + name] = member(name, digest)
        require(len(items) == 393, "Unexpected number of dependencies")
        for name, digest in NOTICES.items():
            items[OPL + name] = member(name, digest)
    edited = adaptations(items)
    require(edited.keys() == EDITED.keys(), "Unexpected adaptations")
    for name, data in edited.items():
        items[name] = checked(data, EDITED[name], name)
    require(len(items) == 398, "Unexpected number of outputs")
    return items


def apply(items, root, verify):
    missing = []
    root = root.resolve()
    for name, data in items.items():
        path = root / name
        require(path.resolve() == path, "Refusing linked path " + name)
        if path.exists():
            require(path.is_file() and path.read_bytes() == data,
                    "Different existing file " + name)
        else:
            require(not verify, "Missing file " + name)
            missing.append((path, data))
    # No writes until every downloaded member, adaptation and existing
    # destination has passed the comparison. Never overwrite an existing file.
    for path, data in missing:
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as handle:
            handle.write(data)
        require(path.read_bytes() == data, "Readback failed " + str(path))
    print(f"Matched {len(items)} outputs, wrote {len(missing)} files.")
    print("393 OPL modules, 3 notices and 2 adaptations. Source identity only.")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--zip", type=Path, help="Local ZIP of pinned upstream revision")
    ap.add_argument("--target", type=Path, default=Path.cwd(),
                    help="Root of the project with Lean/ and corollary/")
    ap.add_argument("--verify-only", action="store_true", help="Check existing files only")
    args = ap.parse_args()
    if args.zip:
        items = reconstruct(args.zip)
    else:
        print("Reading", URL, flush=True)
        with urlopen(URL, timeout=90) as response:
            blob = response.read(64 * 1024 * 1024 + 1)
        require(len(blob) <= 64 * 1024 * 1024, "Unexpected archive size")
        items = reconstruct(BytesIO(blob))
    apply(items, args.target, args.verify_only)


# Project continuation of the attachment proof. This starts at line 62
# of the reference copy of Lean/Attach.lean, after the adapted Peel material.
ATTACH_MORE = r"""
lemma lin_insert (h : IsL3 E) (h3 : e.card = 3)
    (hn : ∀ f ∈ E, (e ∩ f).card ≤ 1) : IsL3 (insert e E) where
  card3 f hf := by
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact h3
    exact h.card3 _ hf
  linear f hf g hg hne := by
    rcases Finset.mem_insert.mp hf with rfl | hff <;>
      rcases Finset.mem_insert.mp hg with rfl | hg
    · exact (hne rfl).elim
    · exact hn _ hg
    · rw [Finset.inter_comm]
      exact hn _ hff
    · exact h.linear _ hff _ hg hne

end Attach

theorem leafQ {E : Family ℕ} {p a b : ℕ} (hq : InQ E) (hp : p ∉ verts E)
    (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b) (hn : ∀ e ∈ E, a ∈ e → b ∉ e) :
    InQ (insert {p,a,b} E) := by
  refine Attach.new_leaf hq (Attach.lin_insert hq.l3 ?_ ?_) (Finset.mem_insert_self ..) hp
  · simp [hpa, hpb, hab]
  intro f hf
  have hp' : p ∉ f := fun h => hp (subset_verts hf h)
  have hn' := hn f hf
  apply Finset.card_le_one.mpr
  intro i hi j hj
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hi hj
  grind

def pencil (h k j i x y z : ℕ) : Family ℕ :=
  {{k,j,i},{h,k,x},{h,j,y},{h,i,z}}

namespace Attach

variable {E : Family ℕ} {h k j i x y z : ℕ}

lemma pencil_linear (hq : InQ E) (nd : [h,k,j,i,x,y,z].Nodup)
    (fresh : Disjoint {h,k,j,i} (verts E)) :
    IsL3 (pencil h k j i x y z ∪ E) := by
  have hf : ∀ f ∈ E, h ∉ f ∧ k ∉ f ∧ j ∉ f ∧ i ∉ f := by
    intro f hE
    have hn (u) (hu : u ∈ ({h,k,j,i} : Finset ℕ)) (he : u ∈ f) : False :=
      Finset.disjoint_left.mp fresh hu (subset_verts hE he)
    exact ⟨hn _ (by simp), hn _ (by simp), hn _ (by simp), hn _ (by simp)⟩
  have he : pencil h k j i x y z ∪ E =
      insert {k,j,i} (insert {h,k,x} (insert {h,j,y} (insert {h,i,z} E))) := by
    simp [pencil]
  rw [he]
  simp [List.nodup_cons] at nd
  refine lin_insert (lin_insert (lin_insert (lin_insert hq.l3 ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_
  all_goals try
    intro f hE
    apply Finset.card_le_one.mpr
    intro t ht u hu
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hE ht hu
    grind
  all_goals
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> grind


lemma pencil_card (nd : [h,k,j,i,x,y,z].Nodup) :
    (pencil h k j i x y z).card = 4 := by
  simp [List.nodup_cons] at nd
  have diff {a : ℕ} {e f : Finset ℕ} (ha : a ∈ e) (hb : a ∉ f) : e ≠ f :=
    fun hf => hb (hf ▸ ha)
  have hr : ({k,j,i} : Finset ℕ) ∉ ({{h,k,x},{h,j,y},{h,i,z}} : Family ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(diff (a:=h) (by simp) (by simp; grind)).symm,
      (diff (a:=h) (by simp) (by simp; grind)).symm,
      (diff (a:=h) (by simp) (by simp; grind)).symm⟩
  have ha : ({h,k,x} : Finset ℕ) ∉ ({{h,j,y},{h,i,z}} : Family ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨diff (a:=k) (by simp) (by simp; grind),diff (a:=k) (by simp) (by simp; grind)⟩
  have hb : ({h,j,y} : Finset ℕ) ∉ ({{h,i,z}} : Family ℕ) := by
    exact fun h1 => diff (a:=j) (by simp) (by simp; grind) (Finset.mem_singleton.mp h1)
  unfold pencil
  rw [Finset.card_insert_of_notMem hr,Finset.card_insert_of_notMem ha,
    Finset.card_insert_of_notMem hb,Finset.card_singleton]

lemma pencil_verts : verts (pencil h k j i x y z) = {h,k,j,i,x,y,z} := by
  ext t
  simp [verts,pencil]
  grind

lemma pure_gap (nd : [h,k,j,i,x,y,z].Nodup)
    (hl : IsL3 (pencil h k j i x y z))
    {F : Family ℕ} (hs : F ⊆ pencil h k j i x y z) (hne : F.Nonempty) :
    F.card + 2 ≤ (verts F).card := by
  have hc := pencil_card nd
  by_cases hh : 4 ≤ F.card
  · rw [Finset.eq_of_subset_of_card_le hs (hc.trans_le hh),hc,pencil_verts]
    simp [List.nodup_cons] at nd
    iterate 6
      rw [Finset.card_insert_of_notMem]
      rotate_left
      · simp; grind
    rw [Finset.card_singleton]
    decide
  by_cases hm : 1 < F.card
  · obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hm
    have ht := Finset.card_le_card (Finset.union_subset (subset_verts ha) (subset_verts hb))
    have h1 := Finset.card_union_add_card_inter a b
    have h2 := hl.linear _ (hs ha) _ (hs hb) hab
    rw [hl.card3 _ (hs ha),hl.card3 _ (hs hb)] at h1
    omega
  obtain ⟨a,ha⟩ := hne
  have ht := Finset.card_le_card (subset_verts ha)
  rw [hl.card3 _ (hs ha)] at ht
  omega

-- Assign k,h,j,i respectively to the four new edges. Each label used by a
-- subfamily lies outside the old support, even when x,y,z are already present.
lemma new_card {F : Family ℕ} (nd : [h,k,j,i,x,y,z].Nodup)
    (fresh : Disjoint {h,k,j,i} (verts E)) (hs : F ⊆ pencil h k j i x y z ∪ E) :
    (F \ E).card ≤ (verts F \ verts E).card := by
  let tag : ℕ → Finset ℕ := fun u =>
    if u=k then {k,j,i} else if u=h then {h,k,x} else if u=j then {h,j,y} else {h,i,z}
  suffices F \ E ⊆ (verts F \ verts E).image tag from
    (Finset.card_le_card this).trans Finset.card_image_le
  intro e he
  obtain ⟨hF,hE⟩ := Finset.mem_sdiff.mp he
  have hm := (Finset.mem_union.mp (hs hF)).resolve_right hE
  simp only [pencil, Finset.mem_insert, Finset.mem_singleton] at hm
  simp [List.nodup_cons] at nd
  apply Finset.mem_image.mpr
  rcases hm with rfl | rfl | rfl | rfl
  · exact ⟨k, Finset.mem_sdiff.mpr ⟨subset_verts hF (by simp),
      Finset.disjoint_left.mp fresh (by simp)⟩, by simp [tag]⟩
  · exact ⟨h, Finset.mem_sdiff.mpr ⟨subset_verts hF (by simp),
      Finset.disjoint_left.mp fresh (by simp)⟩, by simp [tag]; grind⟩
  · exact ⟨j, Finset.mem_sdiff.mpr ⟨subset_verts hF (by simp),
      Finset.disjoint_left.mp fresh (by simp)⟩, by simp [tag]; grind⟩
  · exact ⟨i, Finset.mem_sdiff.mpr ⟨subset_verts hF (by simp),
      Finset.disjoint_left.mp fresh (by simp)⟩, by simp [tag]; grind⟩

lemma pencil_gap (hq : InQ E) (nd : [h,k,j,i,x,y,z].Nodup)
    (fresh : Disjoint {h,k,j,i} (verts E)) (hl : IsL3 (pencil h k j i x y z ∪ E))
    (F : Family ℕ) (hs : F ⊆ pencil h k j i x y z ∪ E) (hne : F.Nonempty) :
    F.card + 2 ≤ (verts F).card := by
  rcases (F ∩ E).eq_empty_or_nonempty with hem | hm
  · apply pure_gap nd (hl.mono Finset.subset_union_left) _ hne
    intro e he
    apply (Finset.mem_union.mp (hs he)).resolve_right
    intro he'
    exact Finset.notMem_empty e (hem ▸ Finset.mem_inter.mpr ⟨he,he'⟩)
  have hgap := hq.gap _ Finset.inter_subset_right hm
  have hnew := new_card nd fresh hs
  have hv : verts (F ∩ E) ⊆ verts F ∩ verts E :=
    Finset.subset_inter (verts_mono Finset.inter_subset_left) (verts_mono Finset.inter_subset_right)
  have hcmp := Finset.card_le_card hv
  have h1 := Finset.card_sdiff_add_card_inter F E
  have h2 := Finset.card_sdiff_add_card_inter (verts F) (verts E)
  omega

-- Every vertex on either template is repeated. Moreover, each Q8 edge
-- contains a vertex that occurs in at least three edges of that template.
def paired {β : Type*} (R : Family β) : Prop :=
  ∀ e ∈ R, ∀ u ∈ e, ∃ f ∈ R, f ≠ e ∧ u ∈ f

def heavy {β : Type*} (R : Family β) : Prop :=
  ∀ e ∈ R, ∃ u ∈ e, ∃ f ∈ R, ∃ d ∈ R, f ≠ e ∧ d ≠ e ∧ f ≠ d ∧ u ∈ f ∧ u ∈ d

lemma f7_paired : paired f7 := by unfold paired; decide +kernel
lemma q8_paired : paired q8 := by unfold paired; decide +kernel
lemma q8_heavy : heavy q8 := by unfold heavy; decide +kernel

lemma paired_image {β : Type*} [DecidableEq β] {R : Family β} {g : β → ℕ}
    (hi : Function.Injective g) (hp : paired R) : paired (R.image (Finset.image g)) := by
  intro e he u hu
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b,hb,hn,hb'⟩ := hp a ha v hv
  exact ⟨_, Finset.mem_image_of_mem _ hb, (Finset.image_injective hi).ne hn,
    Finset.mem_image_of_mem _ hb'⟩

lemma heavy_image {β : Type*} [DecidableEq β] {R : Family β} {g : β → ℕ}
    (hi : Function.Injective g) (hp : heavy R) : heavy (R.image (Finset.image g)) := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨v,hv,b,hb,c,hc,hba,hca,hbc,hb',hc'⟩ := hp a ha
  have hi' := Finset.image_injective hi
  exact ⟨_, Finset.mem_image_of_mem _ hv, _, Finset.mem_image_of_mem _ hb,
    _, Finset.mem_image_of_mem _ hc, hi'.ne hba, hi'.ne hca, hi'.ne hbc,
    Finset.mem_image_of_mem _ hb', Finset.mem_image_of_mem _ hc'⟩

variable {S : Family ℕ}

def onlyTwo (S : Family ℕ) (u : ℕ) (a b : Finset ℕ) : Prop :=
  ∀ e ∈ S, u ∈ e → e = a ∨ e = b

lemma rim_limit (nd : [h,k,j,i,x,y,z].Nodup)
    (fresh : Disjoint {h,k,j,i} (verts E)) (hs : S ⊆ pencil h k j i x y z ∪ E) :
    onlyTwo S k {k,j,i} {h,k,x} ∧ onlyTwo S j {k,j,i} {h,j,y} ∧
    onlyTwo S i {k,j,i} {h,i,z} := by
  simp [List.nodup_cons] at nd
  refine ⟨?_,?_,?_⟩
  all_goals
    intro e he hu
    have hm := (Finset.mem_union.mp (hs he)).resolve_right (fun hE =>
      Finset.disjoint_left.mp fresh (by simp) (subset_verts hE hu))
    simp only [pencil, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> simp at hu ⊢ <;> grind

lemma mates {u : ℕ} {a b : Finset ℕ} (hp : paired S) (ht : onlyTwo S u a b)
    (hu : u ∈ a) (hv : u ∈ b) : a ∈ S ↔ b ∈ S := by
  constructor
  · intro ha
    obtain ⟨f,hf,hne,hf'⟩ := hp _ ha _ hu
    exact (Or.resolve_left (ht _ hf hf') hne) ▸ hf
  intro hb
  obtain ⟨f,hf,hne,hf'⟩ := hp _ hb _ hv
  exact (Or.resolve_right (ht _ hf hf') hne) ▸ hf

-- A copy meeting any of the four new edges must contain the whole pencil.
lemma forced (nd : [h,k,j,i,x,y,z].Nodup)
    (fresh : Disjoint {h,k,j,i} (verts E)) (hs : S ⊆ pencil h k j i x y z ∪ E)
    (hp : paired S) (hn : ¬ S ⊆ E) : pencil h k j i x y z ⊆ S := by
  obtain ⟨hk,hj,hi⟩ := rim_limit nd fresh hs
  have hx := mates hp hk (by simp) (by simp)
  have hy := mates hp hj (by simp) (by simp)
  have hz := mates hp hi (by simp) (by simp)
  obtain ⟨e,he,hne⟩ := Finset.not_subset.mp hn
  have hm := (Finset.mem_union.mp (hs he)).resolve_right hne
  simp only [pencil, Finset.mem_insert, Finset.mem_singleton] at hm
  simp only [pencil, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  grind

lemma q8_impossible (nd : [h,k,j,i,x,y,z].Nodup)
    (fresh : Disjoint {h,k,j,i} (verts E)) (hs : S ⊆ pencil h k j i x y z ∪ E)
    (hf : pencil h k j i x y z ⊆ S) (hh : heavy S) : False := by
  obtain ⟨hk,hj,hi⟩ := rim_limit nd fresh hs
  obtain ⟨u,hu,b,hb,c,hc,hba,hca,hbc,hb',hc'⟩ := hh _ (hf (Finset.mem_insert_self ..))
  have no {a : Finset ℕ} (ht : onlyTwo S u {k,j,i} a) : False :=
    hbc (((ht _ hb hb').resolve_left hba).trans ((ht _ hc hc').resolve_left hca).symm)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact no hk
  · exact no hj
  · exact no hi

lemma outside {P : Family ℕ} {a e : Finset ℕ} {u : ℕ}
    (hp : paired S) (hf : P ⊆ S) (he : S \ P = {e})
    (ha : a ∈ P) (hu : u ∈ a) (honly : ∀ b ∈ P, u ∈ b → b = a) : u ∈ e := by
  obtain ⟨b,hb,hne,hb'⟩ := hp _ (hf ha) _ hu
  have hm : b ∈ S \ P := Finset.mem_sdiff.mpr ⟨hb,fun h => hne (honly b h hb')⟩
  rw [he,Finset.mem_singleton] at hm
  exact hm ▸ hb'

-- The fifth edge of any such F7 copy must be the opposite triple.
lemma f7_impossible (hq : InQ E) (nd : [h,k,j,i,x,y,z].Nodup)
    (opp : {x,y,z} ∉ E) (hs : S ⊆ pencil h k j i x y z ∪ E)
    (hf : pencil h k j i x y z ⊆ S) (hp : paired S) (hc : S.card = 5) : False := by
  have h1 := Finset.card_sdiff_add_card_eq_card hf
  rw [pencil_card nd, hc] at h1
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp (show (S \ pencil h k j i x y z).card = 1 by omega)
  have hm : e ∈ S \ pencil h k j i x y z := by rw [he]; simp
  obtain ⟨hS,hn⟩ := Finset.mem_sdiff.mp hm
  have hE := (Finset.mem_union.mp (hs hS)).resolve_left hn
  simp [List.nodup_cons] at nd
  have hsub : ({x,y,z} : Finset ℕ) ⊆ e := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    refine ⟨outside (a:={h,k,x}) hp hf he (by simp [pencil]) (by simp) ?_,
      outside (a:={h,j,y}) hp hf he (by simp [pencil]) (by simp) ?_,
      outside (a:={h,i,z}) hp hf he (by simp [pencil]) (by simp) ?_⟩
    all_goals
      intro b hb hu
      simp only [pencil, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> simp at hu ⊢ <;> grind
  have heq : ({x,y,z} : Finset ℕ) = e := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hq.l3.card3 _ hE,Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
      Finset.card_singleton] <;> simp <;> grind
  exact opp (heq.symm ▸ hE)

end Attach

open Attach in
theorem pencilQ {E : Family ℕ} {h k j i x y z : ℕ}
    (hq : InQ E) (nd : [h,k,j,i,x,y,z].Nodup)
    (fresh : Disjoint {h,k,j,i} (verts E)) (opp : {x,y,z} ∉ E) :
    InQ (pencil h k j i x y z ∪ E) := by
  have hl := pencil_linear hq nd fresh
  refine ⟨hl, f7_iff.mpr ?_, q8_iff.mpr ?_, pencil_gap hq nd fresh hl⟩
  · intro g hi hs
    by_cases hold : embeds f7 g E
    · exact f7_iff.mp hq.f7 g hi hold
    have hp := paired_image hi f7_paired
    have hf := forced nd fresh hs hp hold
    apply f7_impossible hq nd opp hs hf hp
    rw [Finset.card_image_of_injective _ (Finset.image_injective hi)]
    decide +kernel
  intro g hi hs
  by_cases hold : embeds q8 g E
  · exact q8_iff.mp hq.q8 g hi hold
  exact q8_impossible nd fresh hs (forced nd fresh hs (paired_image hi q8_paired) hold)
    (heavy_image hi q8_heavy)

end Descent
"""

# SHA-256 of each upstream source, before applying any changes.
INDEX = """0c4e1f85280b5bfdde4795bb36a1b633049276a2db5bd2e6b7821dad7d9f50fb  OPL/HenningYeo/Basic.lean
f081f15e25270dcde648742332c1ef7de0c7473a3346dca26de36e8ce8ddf2ce  OPL/Liu757/Accounting.lean
f36e58ec7f8e3d15705bc08fe3676a2001439f314690d868b65864ef2501eb3d  OPL/Liu757/Activation.lean
3df6f66dbf3efd7970a1a5af149670c9437ba946af904ee7ad82cf1207094211  OPL/Liu757/Admiral.lean
9fd840940fa3d0aa0a1ca36c56dbff12bde4f7d82f2c77a5e38299e20e3071aa  OPL/Liu757/Afloat.lean
d50c6f1b3899dd102a5350f49ab1f47837527eedff7c77558a0fd2ff4e192770  OPL/Liu757/AllCross.lean
871e48e3445a8a5632edfd83abd40c4d2cf429555c00cdbd9b46f4c4888034ad  OPL/Liu757/Amend.lean
169a7cdacd254506d5643814b6d3a9c76646d8d6a1ae0f6da125bc6c48e96e12  OPL/Liu757/AmendLedger.lean
3db8cb426c575bf1c1466cf5aaccdc395c8ffbb4e8cae69fdf3269e20bfec244  OPL/Liu757/Anchor.lean
5ad031b8f0c12187e814cc2844775ac049011ed905c4ddaaa79052e628b4a787  OPL/Liu757/ArmSignal.lean
8d62247c11bf9e8489775124ee4c4a128660bcb3db9769262655f72d9c753f24  OPL/Liu757/ArmTest.lean
0fd4c572c81b452c44cee5c33add2ec3506854d4d8bb40a60fc0b9b62ec2fc91  OPL/Liu757/Arms.lean
491dd095110542a627ae5f5c25efa7ada46ed25c3a65f2d89649f943e8979862  OPL/Liu757/Ashore.lean
87b3c3cdbab6b9aa32b0e4b4346b8b794e4a487358c71200a4e4d676aa835e44  OPL/Liu757/Atom.lean
d793cba64ae9c2b456279341236e217f78ea91f65f02fa83cd835ac010d6d7d7  OPL/Liu757/AtomCore.lean
68a26b5c23fd8473ad9d850a07d619bbd4190e4e2a9cf46b5d95f3fe8a966332  OPL/Liu757/AttachRows.lean
92ad86e54f8980895cecb5d47fb622ae4eb27b06032a9bd9ba195fdb6b1d61b7  OPL/Liu757/Avatar.lean
92e84e06b7274096408591799cfc061d3e16a049533a046c9ffd8928a76af04c  OPL/Liu757/Balance.lean
e5620a2183e0ac357dd9d607068150988ffd59c34f7592a1984c0c82fd7cd009  OPL/Liu757/Ballast.lean
61cab620a65c4a41d59e1dc2e3654eb81ddd07630819fc23a7eb95e8f10cf686  OPL/Liu757/Banks.lean
2ed7f45b80865a320acd9a32542b5d8def938542ebf337d98a675dbfb7a3bcae  OPL/Liu757/Barge.lean
58783f9950a41566bcd025d67e18d638deccda0f0d01caa343cfc25b492af367  OPL/Liu757/Beacon.lean
a233c55e1d2bd355c4190d1d1ec5512f18b6bb4eb69110b5c254834e7e74b05a  OPL/Liu757/BeaconBay.lean
320cfa8e3326d5be655b41cf29943c9fa1943a36f8417d1fce44efb642d72e78  OPL/Liu757/BeamLaws.lean
ae5a5ff208b2ce4330891661a16c7bd0b5e5559d72e87aff5cd9319f08733edb  OPL/Liu757/BeamPairs.lean
263e0e73b851bd9c90a03ba21cc79451d219bd9b39b4f2b8d4fbf7571f17ef17  OPL/Liu757/Berth.lean
5ae73564a39655d61e533ee3badc5a23b74f52ec0d478ebf0931a0f5e1b75808  OPL/Liu757/BerthRank.lean
cad851d62a0eb54c810e0b0f4164974518161361b78a8bdd2205c8ed5adf6869  OPL/Liu757/Beyond.lean
d6e8f38fa4e1b4adcde7cf5b940ec5b07622c16d7109a2135fbcb1061feb303b  OPL/Liu757/Bicut.lean
85052da95d2d4ec696dcdf13a95f3164eeed40850650fb24c72561549291e732  OPL/Liu757/BlockedPair.lean
31d49b6e78fc9a7b5445b9f8c96b8dbb402ddbd1959f1a82681ba6f2fd274e00  OPL/Liu757/Blocks.lean
8b3a9fcd821944d189a39365ea37865b54c534a2d9a43a3368ce9bb33c9f54d9  OPL/Liu757/Bloom.lean
6ce1c5dcf3024b0802bbb431d6328b0f4e539a8c3ebef90bb61a7df2dbd0c889  OPL/Liu757/BloomFasten.lean
99a7b85ff50a8e42b1b82c42b5999fd1f456e57b6001280e61d55598f62e6130  OPL/Liu757/Bodice.lean
1986b253db75897047b963070b1afbd4a59b31ebc1076233662ba664f2767793  OPL/Liu757/Border.lean
2c5b0a3a7508c7c5745f377be759f3511daaf01652a1884a5bce3d98984d9695  OPL/Liu757/BoundCommon.lean
c6d7f4f4f7f6d3e72772fa0a4e6e9a90ee51c4308f116ea10661726173129ce5  OPL/Liu757/Braces.lean
0283a91060192dd667b179de1d9544ce5f948deb1f7ce6c34b8f25ec2799f7c6  OPL/Liu757/Branch.lean
225cb22c5f9adac788f0d2a2c9c611392b292da764b6132d03a629c14676084c  OPL/Liu757/Breakwater.lean
854e859a729689201aab3863932a89bc8c407e2ec0e72b88fa7bcaa950e20d58  OPL/Liu757/BridgeCut.lean
202ed13c8c02479fb43a18561119386d0b19f9d32bbb2c71e916469c6215b64d  OPL/Liu757/Bypass.lean
314c3a3ac1bf5f4347ba2b360acab0d7013027d88eb5af6bb3a9b94c68e75565  OPL/Liu757/CabinBoy.lean
f9fbc8c8d7e3dc2e5edb02955ddf93fce21999c0f4ba0243ffea5f7618354f0d  OPL/Liu757/Cadets.lean
17f05921dd4bbcd56ce5a284593f029c4cbd86a6a0886b5a61d37d55e53760cf  OPL/Liu757/Cambio.lean
07498c60ed550f5ec554d90e7606c0a715490255ae738f19cc7dda5ce7dcad42  OPL/Liu757/Canopy.lean
043df3664f59170187d35fdda0a8183f91d4be3888db7efd31adb942dbce87dd  OPL/Liu757/Capacity.lean
5fa18e64a717d55dfa1d5ea50bfead5bcb8f6519fb9f44a58a1cf725f888dfee  OPL/Liu757/Cargo.lean
3119d726ae4831fe920fd8b510f7a798e83638f09b170766a0226f85e495fe53  OPL/Liu757/Channel.lean
344b7a5179babf3381b581193bcd2d1b8ed520fa56fd89faaa48f2cf7d749d6a  OPL/Liu757/Circle.lean
8dbabf0b275677f0dce30f3aad061eabf5858ba8a2db43e520aea12774a73f66  OPL/Liu757/Circuit.lean
7df7ba1f4f18db149623c3059721750ece0a85666538d7e9277a595a754909a6  OPL/Liu757/CircuitPin.lean
201289302957c939eb6ef74cbf143443c98ba25a7f1ce7b7a2603c0261bb9b15  OPL/Liu757/Clasp.lean
b4dfda77408f016a504ad92f25571dcdf4a9fa18eebaeb0ed5656f385e6a2a81  OPL/Liu757/ClaspBill.lean
607274b59f74832293d3f11d37d6c57d6347fcc8cfcbf2e82aa5ee5e47ec986d  OPL/Liu757/Completions.lean
95be243c65db1d980a684723b4d575fa2bf989d8b37ecbcb9f4e6358a4a9290b  OPL/Liu757/Conflict.lean
00ae404bc4a6b842cd3bb61989577e00de85dc64e8c17399945fe5b86ba463e4  OPL/Liu757/Confluence.lean
5c5e86fb4fb58232de82590fd8b14ac1e7c74998dbf5f3d6712f8abdd2294fc0  OPL/Liu757/Congested.lean
effbc7069ca4d49248c6c94480e3ad3ce88d396d9063a1f12099df06ff22f6a9  OPL/Liu757/Core.lean
2985449c0771f4d8d27289bb25cd76a1c6f0f9f17e4b167efc47364445444aaf  OPL/Liu757/Cost.lean
4be3175325a4d9e5f6d37c6243688195cf941bda3007fbdc99a15733ce1e15ee  OPL/Liu757/Crest.lean
3189d0e588a1c038def951e3d4c89631ec28c82d8e7dc08869d4079143caa81c  OPL/Liu757/Crimp.lean
3da08cd8948baf1799945f84b37d58b95133ddd05f855e722473eef15cbced3b  OPL/Liu757/CrossMast.lean
067668d2be21f57dd0f58b499e0871df563c61ec71fc3c6bf32f1bf276eeb809  OPL/Liu757/Crossing.lean
5f3d052886130fa0a1b5ea438728f31188edf685e675f10e715ad4032a182939  OPL/Liu757/CrownBorder.lean
4b48e733db9fb4e668507e7e7148bfa63d236dfaa7f9aae404bf9c96f3597a39  OPL/Liu757/Crux.lean
71218f90a4ebc2bbbb60910c7f4c3d47c441efd36a8c3e89f851dc1451c0485a  OPL/Liu757/CubicTable.lean
fb4673430424525b8f120eae1f5558b8ce412183e70de39b329eecad1f3467be  OPL/Liu757/Current.lean
625e31701c14ba760e0f20d68fad35f9065e5747c68abf5f9ceaa02f174b4339  OPL/Liu757/CutGem.lean
ebebdadc3dbbc69c36b45f66688794d50b5d3266330b0c02bd535ecbf240625d  OPL/Liu757/Cuts.lean
e2fbb833f70e84340cc1286ab6c3784829404bcbc79c1b9fd0ae08adda4958f8  OPL/Liu757/Dart.lean
23c3c3cb447ba3118e42b9723756d759e9405db209abf428424b68b1ad7d9c7e  OPL/Liu757/DeepSound.lean
92f91b789f86af2048e4ad2afc328ade98f3cfe4ba1cd62c5b48723fa11ddc2a  OPL/Liu757/Deficit.lean
4989700040fd7e0b2063466a3fe1a6d88eae29b2ce7e50bfc51f49f1e3c4e642  OPL/Liu757/Degree.lean
24ba5d167f72d7a6e1387c1d2662e13c80517b37a07433be2962fd92975bb186  OPL/Liu757/Depot.lean
6b72480f3e9de64a2fe97c8d11ba6b7cd8b2a127e0a7f647bb2fe5231edbb685  OPL/Liu757/Destiny.lean
06bc44451a9d578e19fdcd2d4ea52d013be2a5265913aa3ac1c3bc7164740ff7  OPL/Liu757/Detached.lean
69f3cd029707153e721d3b36c048361d8a94c5e7a01da840587fb345cb5e688e  OPL/Liu757/DimLantern.lean
5bb141484667e6f6ebcdc422617bca3717491c5bd9f9e8769e98518981c7ebe4  OPL/Liu757/Distant.lean
8b2343f4550ddb994944f9aa3b841b34b59e844f7ded7aef9b90ee0c4247f260  OPL/Liu757/Dock.lean
5ed080957050638d303cf0962f384357b47dbf0cab63f63d42b0f5e5740645c8  OPL/Liu757/DoubleProof.lean
34171c988ae2e6e69d4768d0fa2501d06fe32879cf3a9030c41132ee41518f9a  OPL/Liu757/DoubleStay.lean
11044a1a42ff35cb81ff3cdf729313a7097b62a98625925a896b4bcd069f02c9  OPL/Liu757/Drifting.lean
563144688297ee7cdfa521ef3382874e59adf9e52b1f3a9e005dd095fdf12ed2  OPL/Liu757/DryDock.lean
16e14001b376393db26569aeda15644423b42f73cecb5dd9b8745c4ef7c0a6ac  OPL/Liu757/Duo.lean
647f0ec8dd183514f208dce43c00a80788f68664469642b85a5b09cce6e73a2c  OPL/Liu757/Duplication.lean
d59ffa0e0d749cf982ee0214bb70d18d5b4a2a144eabae9598735575924d0315  OPL/Liu757/Elongate.lean
ff6ddc55cd3d3e44f5a458b1c247587f65195c8698c16189b2c6fda91cfd647d  OPL/Liu757/Embank.lean
452ca1f81fdeac8a675d2f3c78eab66807256c67eb182e816ac232c384db9223  OPL/Liu757/Embers.lean
75125b15fd5e5a357e4273ab5391f60687bf038f1bc988f2412727c2877b7dc2  OPL/Liu757/Enclosed.lean
531a49c936b46891e542a19fe8385bf5d3c4abd92f8b28a7ecdffda52a94267a  OPL/Liu757/Ends.lean
1e137cfea2e6e1089e92df3d62cb2a6aac64459ea25cb6c3f8a332ec6196af04  OPL/Liu757/EqualBill.lean
3e2c433d571f37dd9c79fd8e7d332e63bbee5a5f7a5d1f73da11656d242d89c6  OPL/Liu757/EqualReduction.lean
b1043e400f81f8982b8daa60ca5c873b739cba27132c761f6e6d1940b1f8afa4  OPL/Liu757/EvenKeel.lean
d34db5296590a82ce163b1fbc59dbfdf38717278cc6d38e6420b80ca651bc4a3  OPL/Liu757/ExactLedger.lean
962a09d282ec194dcea7564f84e96d4eca3588bf5091f59adab6e4721249633c  OPL/Liu757/Expand.lean
37c31b5b5515845733f3fe027b99e18f333b5cebf264ba287f8575d0a55d2307  OPL/Liu757/FairChoice.lean
f0120b5885d87afdf5a0a39886007965f60ebb74042ce4a2df8ffc44017b8051  OPL/Liu757/Fan.lean
e54d5a4d3e2301aeba75b29ab3ed6e492ca83db2716e12573b35cd10285b303a  OPL/Liu757/Ferries.lean
481c1fe65caa8d33272ee1dab6edb6b3a33620e93a12d3a6a2891f3e5d128e83  OPL/Liu757/Figure.lean
a5ea806c59c8ad5fc5e1ccdde9adced82c79888d68202d4b4a5a9fde11e6353c  OPL/Liu757/Final.lean
669bec6c6864a1456e5dd142c427368d40c03b1416c160173e2ec8a9e9870fcb  OPL/Liu757/Fishhook.lean
027ddde46a74dfa88dac97e9ae1efee7662942718511f3202f4bd1cd8939c202  OPL/Liu757/Flare.lean
7ba1946278cd08191f1280710ee64c32b218c5b9ca942b1fe7be8667ff3348bc  OPL/Liu757/FlarePrice.lean
c2fc893662ee52ba4fe4e3b035ae2950944f0ac1ee50ee4bed4f0445684723dc  OPL/Liu757/Fleet.lean
fb8157c39a59f29c119b400c5de53059499debc9550578baf29f87c97d704ffe  OPL/Liu757/Flock.lean
d5e4b5bead371e8f46844c25bb3d6f66e04cad87311358784b8350e6636f74b6  OPL/Liu757/Floodgate.lean
3134d7e5c4762e917fface354412447fd8aaeebc459642ea85c00d8476b536e2  OPL/Liu757/Flotsam.lean
ba07cddb3999c3c03246557773f36e7b5fb7d617758972d2b919f7562a34ba1d  OPL/Liu757/Flow.lean
cfd72ce33541d5faf661529815b45ea2fb832b8d028f5cddaafc7ef70b539f67  OPL/Liu757/Foam.lean
733abf9d0e6011b792f9dba064b0b985f00ebd9b9e148871b2a9d2096b99ea83  OPL/Liu757/Fold.lean
77758e6f56d7915b933ec907e5dcc24305a946983907df4d77d95ec0b92af8e5  OPL/Liu757/FoldSeven.lean
edf2e9d88042124a94b9aadc71ffb0d59a52c48e75b4f5443c1025705b671947  OPL/Liu757/Foredeck.lean
7a716a683a6befd1ed9e12bf37f7ceda12b1662ec189e0bc1e62d4f268999f11  OPL/Liu757/Four.lean
2874668de4f0d83138424298d32149bbc67ef4b0a5857adbfe19942f598e5d34  OPL/Liu757/FourArms.lean
cf75110d4e8623700fca18d80857eafb31797c054fc124feb03b829f19bd33b5  OPL/Liu757/FourPress.lean
9b0b805f918c9fd6cf62aaff57f85a89218109c8b9f172d79da678ce960501ef  OPL/Liu757/FourRows.lean
5837318eea20b24f5c918ee0bd31b5a38a9b306c89fa2578de17f9452dcecf95  OPL/Liu757/FourSails.lean
8c3b37dd9b983918e7690f1a67b2a326272cebd6600a8fa2d252dcc2dc4f756a  OPL/Liu757/Fourth.lean
d83aad4f93985fdde2a129c265163f270fac4aeaf09153e6cd5c7f04071d0932  OPL/Liu757/Frame.lean
f5ae32d674f087e738733bc6db7f9d601913581d86010b19b2d60eac8e590427  OPL/Liu757/Front.lean
9e7f48154cfae75fa97712e9851e501979ad279fb9b994b7af61a93a7101eccd  OPL/Liu757/Gauge.lean
94107d1888e4b238b632b3502a612cb9f92a0c42b650ce77765b7c7b9875c4d8  OPL/Liu757/GaugeRing.lean
8aad4a175064ad4ae3cec3f0654241825918585e9ef7f1e3d55b7af87299d72d  OPL/Liu757/Gear.lean
f14e30864a1bade12db74d7f7b65f6f748a766106b793241d71435a59639f75b  OPL/Liu757/Glow.lean
7bc5ebb918b861f2404d6efe4f97c60180e47bbe28092082ea8d8ae5831bc553  OPL/Liu757/Guarded.lean
b42cc1e58daad02895d49e171439dc21ce1919c0e3b44783713c9fa18a239d09  OPL/Liu757/HallPress.lean
c388671c5d63073e8e27451e7ecf6b990874edf8c2f49816209c5d8c8c41c839  OPL/Liu757/Hangar.lean
b287044c939802a20d92d2cb4b24cae1362c919e0d716128b8756022d1216aaf  OPL/Liu757/HarbourDue.lean
65361acf3f72fdcb22be01b2ef4aff07e712a9c95c6214a667d3442dbac2dc61  OPL/Liu757/HarbourSum.lean
2c44c970031e4546a263319e14e025f100c1f18f5de74b3663b6426ec1b0effb  OPL/Liu757/Harvest.lean
004a043de0f8967e3c868956d23a7c2b939ed9d1ae7a0548f88c903c9cdd1e4a  OPL/Liu757/Heads.lean
33e823a80f4b773eae7b04b5ada9dcbe6d99b6e3c19e0d0b3595e9bacedf8813  OPL/Liu757/Heavy.lean
8a2c13bdb51cc03104630b7d3c97290c6dfd5641e232da351aa0315544266112  OPL/Liu757/Helm.lean
5ef9d0e37bd7e3eca1a3708e8e96d5346a670184738b2bfafc846a8bd6b94c53  OPL/Liu757/HighHarbor.lean
d6cc89c26e3aa340bafa8d045c65f06e33cffb81551956f1785761fef94cc508  OPL/Liu757/HighSeas.lean
cb548063211193353676567ce681cce997a28b154b0f7f07591001ae7f4da7ba  OPL/Liu757/HubEscape.lean
4911a1ca33c619a53e8fc88413d52b2e1a7d70e0a56b64febe4eb2db53553bd2  OPL/Liu757/Ignition.lean
49d54c2414bee0249f918e602a2e93b3c3de01b74019f6ea961e7c4b36d5f6b0  OPL/Liu757/Imports.lean
a94a410c90546313f8cee296c93a3ee9a4e9461515869859e070698c8cce2c8e  OPL/Liu757/Independent.lean
40bec8cc9bdf285f28629f7881bf02b754522bb6a0148a1191ff0e9cb9e4f7d8  OPL/Liu757/InnerPrice.lean
656c13393ba9cde2f623bd23393b7aeb5f8c8bdb676c16e76247c7df4aafcaa0  OPL/Liu757/Jib.lean
7b3d84408c58733f65b5a50800f513f912c33bf62420bd3d96fa02e4f213d345  OPL/Liu757/JoinPoint.lean
0348354fef27897ab331f6b9589decf3957f9d4ac5a3d184040bc63ad53ccc05  OPL/Liu757/Joinery.lean
b89e75223e049088f824c68b583dfa151391d966d17c6de1b0dd9d1b188d4407  OPL/Liu757/JumperEscape.lean
244109d24cb72f5d103b7c546860e39ca626aaf5308178420b7b4c2320a99dc3  OPL/Liu757/Kite.lean
ddcfda470c0f941c03b3e350a5de5e839bdb1131d1da355ff43d12cdefd3dbac  OPL/Liu757/Knot.lean
6094ffec94eb5489b49e3e4dffe648da0c78ab88b5a86707a6ef1681bd7434b0  OPL/Liu757/KnotBill.lean
387be79a5fb19654d8b29bd90522a27d1acb016d069ff928c84ff4e09cdd0778  OPL/Liu757/KnotContact.lean
f4bca101afc45cbb6917b2d9ce5e2671997d837b8c55ec13bb03eb256caff78a  OPL/Liu757/KnotCuts.lean
22a374bbc4cbaf5b7a423c5a900b509a153f6798794dc3bbe18d89908a42f263  OPL/Liu757/KnotPatch.lean
4dcf70398dc527ce7033bf73ffe66d23202d159aa71db3152635bd49f8b85fc0  OPL/Liu757/Lantern.lean
bcf225077f58edb8efcea1ffffda27aa40607f794b0a2a1ea1916202a6afc2f5  OPL/Liu757/LastHarbor.lean
9f6da0a24c71385f597858b06670263508c2aa5d66af421ecef371b64302ec30  OPL/Liu757/Leaf.lean
708d677e6fe3715109700d656c6a8d24f139fd4d60474cc330ea31a29fd86e53  OPL/Liu757/LeafArms.lean
d594c177b438b28b810f38261e45a9fc9f83fc1912e756bb18fe0eeec7286e20  OPL/Liu757/LeafCost.lean
21edf691f572eacba4190ad5a89aee5139ca8403f969824edac47f5627b2760f  OPL/Liu757/LeafFar.lean
57bead89e45a23d93982b7e52a1018330a6e27609a82e8a2b8f759632dc4cc60  OPL/Liu757/LeafNative.lean
c351a26ef7731f23d5409dcf7416d611d1c8ae8f9979f420757f2c9544a33faa  OPL/Liu757/LeafSpend.lean
1ba9613216e93d0fa0a7a117193d8854dc1dddb71b957015843e60ad12a61cd5  OPL/Liu757/LeafWhole.lean
d60947266bab107daebb0a1f12ff9b57390455315535a463b5fbd6afa2e29235  OPL/Liu757/Leaves.lean
1a1e1932f398d697c9232ae506a5c3a623d5c5ad5072fbedff520827dc6e8bf7  OPL/Liu757/LedgerRoll.lean
9cd9629ee70dbcae4d6fb6d91b4cc3c57319867a68bcf65902c873806b2f751e  OPL/Liu757/LevelPier.lean
dc910993bb50476a9cc7efc41be92d7dec8ca95a35affe503ca0a25ac024e40d  OPL/Liu757/Lifeline.lean
e228fbcbfb82c2dcf6c2030e0da29cc4687e6f0272dae6151cbb19eb5b1a8df1  OPL/Liu757/LightBridge.lean
c6e131253805d6920d00b289e2ea08ecb80bfb7feb91213ed35b4d081ae3fbf8  OPL/Liu757/Links.lean
3cefef7a766bd848830a3f3cbaba7acd52b8c2d015c91d36b305260d38f3bdc8  OPL/Liu757/LinksBill.lean
b91d7a9fc5f4ca651641ad7d14b22e36185cffda671db21e470b2c9d984a429e  OPL/Liu757/Live.lean
cd3651d4d257cf6ed616a4397d56a71b75bebc50e58c2258110e30c0c2279908  OPL/Liu757/LocalPrice.lean
37d01cc0b7c648feec9a821efd5c46c49d2f8593750eb02b89e93931f6ec0eea  OPL/Liu757/LoneWire.lean
23744e349cd72e317b424da0aae433333ea6bf4551fd183e1fd907f73ee878a4  OPL/Liu757/March.lean
b30c1af4a28910a9bb401e67e684db8c978368e4fbd3cd530ae1a358fb872463  OPL/Liu757/Margins.lean
d101ad5a9f58afe62d1a6d6b645825dbec0615f66ff1a25141337e40338a21a0  OPL/Liu757/Marina.lean
10a398158321de35443fd50f238d571cff8e79ac7814f7e6718f5e25510b5216  OPL/Liu757/Mass.lean
1f3d87a436868f6c5e01f495f763c1e358ffee992e938928b9a6468d38243b0c  OPL/Liu757/MatchThree.lean
1782ae0edab0335f41e963a77a7aaf4429e0e40bbd2192cce39c22e1c735d92c  OPL/Liu757/Medal.lean
566ace1d746652fa665f6ae0941cd74d2ad6ea0d2480fd06d75aa06c57010279  OPL/Liu757/Medway.lean
0317696a6f6960e0dac8e54d1ae30fe5f5dcd2cafa76e1e130da360668bb02b6  OPL/Liu757/Mint.lean
812cc65b61699daca670943503f52f99ac6af6a6113af9161f2a180ebf8adc18  OPL/Liu757/MintBound.lean
b39763d6a2d7cbc4efdab6dd5127612f0499f051293a2a310062c04aa7ea1c4b  OPL/Liu757/MintCost.lean
f5fb8750034f47109611c5eda3bbf69f9d00f872de1f5b6751877fd0e17db5dc  OPL/Liu757/MintPrice.lean
d279c42503f935c1860d206a843fd0843ec7e74fd56b0d32448d83df716933cb  OPL/Liu757/Mooring.lean
aee3386f7972efe9ffc3bebb804ff1396978aa26a0cfa59edbf79b58bba3b798  OPL/Liu757/Mortise.lean
efbd2c4b10abf3f44a9dcc4e6ba7e77daed1a91a35b2cf0a2a51a4dee9a3c792  OPL/Liu757/Mounted.lean
3803c77161248d02c13858a7de6408ac189e58b6940c8fe1e625f454fafd7155  OPL/Liu757/Nip.lean
db1ec9f90c46e59a98e85c3efbf530caa2ba770c904d4fd1a6aff22811ec07af  OPL/Liu757/NipArms.lean
c1fdd94d2426f60d22bd774b20900433f66d135e4724465e072f10e1ae511124  OPL/Liu757/NipAvoid.lean
e5dcedd0a6f69ed6e1debeba981e51add9b495494096f7639f6699c2c7995088  OPL/Liu757/NipFrost.lean
49059269a26bc0adc20958f72c799c046fd1b4d60e63c9395676902525447138  OPL/Liu757/NipGain.lean
3ef30f75f4c805508883466a566349d10bb537923feb4162653a5db09ac5e579  OPL/Liu757/NipNumbers.lean
8e37bfaedc147115b98e8e83bc307fe365893d3beaf0798282860d003abca90c  OPL/Liu757/NipOne.lean
a5bfc28f4ee28fc510e43933241dd7603a2e130ed90eefca7d1eb3a579d274e9  OPL/Liu757/NipTwo.lean
7b31c142e1ed1fb41837191f8c0053d2bbf56e558255c4f6dc42184e0c7df410  OPL/Liu757/NoBloom.lean
b70ebfc87f39b7c986832a52aa017da3c97ced6c2a90d4e5658b6b1af2026262  OPL/Liu757/NoBows.lean
bff5eb71196d8db5bc95a1ac5128d07d1aeb65a00b494861ca5305b250a784d3  OPL/Liu757/NoCrest.lean
50291cadb29ef6bcd35ab37a41657c54829d4df5fb05d437e229e5cc6c17f13d  OPL/Liu757/NoDouble.lean
f1b0816bcf25ed39302b0915876e95ed2dfa0e00b809196bd3cfad62eeab55dc  OPL/Liu757/NoFeud.lean
06c43994e491a33b2fed5ce4d778695b33aa784b45c2015336b5afe73ae34884  OPL/Liu757/NoNip.lean
a44de318a32250f8a74c6ceb812d5b25eaf1a803e0c48a052a428ca493532869  OPL/Liu757/NoRefit.lean
c6e2e101caa37639e2b70afb46a9acc7ade90cea0d04d2b9ab747a516a081a11  OPL/Liu757/NoRibbon.lean
edb73d92567f840aced6a3011fda7dff6e46ffd8ca1a71e55908b22648442eed  OPL/Liu757/NoWhole.lean
ea3b18142dc551a9169ce77653a664b07c3fb042fa7887cc31462420ff19f5c5  OPL/Liu757/Nonleaves.lean
2055d02c2b4795ebdec8df1d68bdd4458ee59e7cc33cca900a142460517cd1c4  OPL/Liu757/OffsetBuoy.lean
41dd5abe2f08a7cf9da083fbe7006d79c7988426c799a1c747559463c580bd70  OPL/Liu757/OneSeat.lean
a80d481703e02d636a214707024e2270c3441cd15def6fe0f83cd31cc237d09e  OPL/Liu757/OneSlack.lean
eefed2db379d9631ea521996fc55a2b305f54d95c1d903f1b2b9be2672bde5dd  OPL/Liu757/OpenArms.lean
a7030c0ff3424de59cfff7286a7565c9dafe053ab11ea72b4cd3e62ef389c80c  OPL/Liu757/OtherShadow.lean
769636302e3806ce7e48dc856ebcc45973e7507ad24160ecb45d16899da3a94b  OPL/Liu757/OutCharge.lean
fbd23b937aa8dfb4ed635d6f70d75f12d9709fbe81517b6f14af23d14dbd996a  OPL/Liu757/OuterRate.lean
a87c9972f4c8c8daaa3b7d6086477c4ff3ec0be9225f4f43da35798ac14545ff  OPL/Liu757/OuterTight.lean
0d91d175b7ac7574c345b4ccb42431d61f22fda1874c216a7a04f885831e250c  OPL/Liu757/Outport.lean
c3e6f8333fddb9583d8ee81d77328e006ea03a57b586ed8aa4df5cf61f862668  OPL/Liu757/Outside.lean
27319beb376120378a38d192f5b267ffc2aafa53606482e288b618c793452ed2  OPL/Liu757/OutsideBill.lean
d4a05f1adbec8bb0c28e9093a8d789a5a984cd9a95725779a0caba40ca100eb9  OPL/Liu757/PairCert.lean
539b7f87bf4784d7415d443b00130b6e9c5235434125bded9dd90780fe46fd5a  OPL/Liu757/Panel.lean
611aec4445326149b1af2e2b3dc6a7903098e02897d70771417791a425524231  OPL/Liu757/Parade.lean
dc905cf3b480ae37227c69dc654fdd56b3508b25ffef159e5cd63ca76a1dc4c1  OPL/Liu757/Passage.lean
573467f013bbda63b9fbe9a73051c6b9b0d9bddba36dea8e30d55f620ae5456c  OPL/Liu757/Patch.lean
6c5a48dc13ab02295f15928564c711c124719dfe1bedbc3852715ba496305fe3  OPL/Liu757/Peel.lean
968d1c0ebcc9569eff9957da980059376cf07b6f1644e7e91a3aaaf7565e0e8f  OPL/Liu757/Pendant.lean
db402b341f506e109e6b56007962376d3dcd8722e0ffac9f258b2e44a6f14513  OPL/Liu757/Petal.lean
9c05d4339d8f61e81970faa6938b3434d4c2063d5b73079ec39a111f1db18e7e  OPL/Liu757/PetalEdges.lean
fbe09ab039c150b036569d6a7213e7a74e63cec912f921a76e3cbc809e03603b  OPL/Liu757/PieceBound.lean
5cc40cd6d6b764d9cd9fcb9384f4f06dc703257313048c6612f7423c9fa1a3a4  OPL/Liu757/Pieces.lean
8f8ca911dc109ce9ab87b3dc25baa40aca1ff82fa445d675dcd27a0e3320818a  OPL/Liu757/PilotLight.lean
67504a07a65a72f11586f9452dd061f2b374f90872adf1baafced7923ca45449  OPL/Liu757/Pilots.lean
0951af6eb9eb3b63b256b47f13d990447a25abd21cc5257b6bf070088cd1df60  OPL/Liu757/Pivot.lean
d64dd9b5e28beb1ef6b0a8e8195276714a2397ea7754d4b1a04900858ff0cdde  OPL/Liu757/Planted.lean
53613b93bebfb9c13c5e460c8ade040d155d8f528d86d3843a9be4514599960f  OPL/Liu757/PlantedImage.lean
ccb31f023dafc3f6fcc233a7a913f6027c72ce46f169a1825d555a86d648e5ce  OPL/Liu757/Point.lean
c59ce169c134348aae009b541e3683f192f8d518b06d60b19a8dec5940643d96  OPL/Liu757/Pontoon.lean
a26e2ab58fd1c8e2e1937b95391e64497dc9df99a286560c4b80f735833e814e  OPL/Liu757/Position.lean
2b3af70c9b76a601c28bf041854d4f8cc1b5ad5c91e9b636cf7388a0eab91d63  OPL/Liu757/Prescription.lean
e6852410edc415da049515edd4aaa596c6d1286765db6bd6b05274942baf4d51  OPL/Liu757/Pressure.lean
aac65389a27136fa7ab824dbdc9a0d621016f45f0ed896d3dd7d9505b418a76b  OPL/Liu757/PrintRows.lean
8e4dd9e64c99dfbf327460cd9a92da450ed7066063e56148bc26b1ffb51f4c42  OPL/Liu757/Project.lean
e1f2fd5718ab9b0ebf5ae44f287d41f20a76107f40d6836c6c4984b0a65456f4  OPL/Liu757/Prong.lean
3dea366f94f20146a314fd46d4d9626b1f87ab8e42f0b5b08a09e5435d74da1c  OPL/Liu757/Prospect.lean
8d2093ce2bfd42654c9d70088835d681d04927eed8797e11f8bcd9907c400df6  OPL/Liu757/Pruned.lean
d92c6e57f6284e594c9446eaaceec7310c9736867923c84bb3df8fca748c0733  OPL/Liu757/Q8.lean
444dba5f786fbfdb1153d64b9fbb8c007bf1d8d5e9c0bc0dcdc99d78b0d863ed  OPL/Liu757/Quay.lean
bd981d47cb10fe0f110cbaf19ae6e2748aab981f7c6333f58eac010cab41eb67  OPL/Liu757/QuietCrimp.lean
bea103af52a18fada69fd2c5c013e1e46aa073522c72d1e40ce42524ad2bd4a4  OPL/Liu757/Rack.lean
1ff3684d0060c1ae08209efa661c47fdf551d371868120aa66717b9ec8b7afc1  OPL/Liu757/RackExclusion.lean
8d3733967846e1556af4b0a430a6265e967e66bdeaaab0b4a5641f5e0c44dd8c  OPL/Liu757/Raft.lean
0b3c667fe3102570c9d335c3e1640290bb1dcaae81a9867d2b3226a588cbdb3b  OPL/Liu757/RailCert.lean
eb4fdcc6158a2b1572d3b9430132b6ed0384e7922ebd23ad21c42cef2d8f7224  OPL/Liu757/RailClip.lean
582a50bf521a08fcd5ae787ae505daa3e0fec504295dd2075992c7639c58dab6  OPL/Liu757/RailFlow.lean
2cee5e3359239883ed9b26deed1a6bf141cb4ba0fc67e1850f7132f6c4f53efa  OPL/Liu757/RailJump.lean
6b32df3b8b5a313d199de20db9b3373ca385749378bf4d86c226dc5ed94ff2a3  OPL/Liu757/RailRank.lean
bf245117f62b8f5b8cf4f0654c683ad63fa8e06f78c3d7b76be13d70cdc5d572  OPL/Liu757/RailTight.lean
568ebd85a5894d46ea3905319be3f08e39bc9d5f39de608c496e6f28f148cf1a  OPL/Liu757/RailsWide.lean
adbb73c0f1af887ca03869a0860716f8defc3637c2c11178662e9c80086395c4  OPL/Liu757/RealRunway.lean
4982648add4609726a30878c39bf0ada6cc806dfa7cf816f10a666fe4023d131  OPL/Liu757/RearGuard.lean
5fecfd485f22382d157112386dea6c8191abaff2b4ccae016184021ff7d211de  OPL/Liu757/Reduction.lean
6f698a808572acf5e04076759a8f711f4fd36fc8c1ee93512424a7e0202ba15d  OPL/Liu757/Redundant.lean
21aa94c342f4baf242781c7b69cf2894036176ec81f87621d627c296d696acbc  OPL/Liu757/Reef.lean
a524538d747ee8f78ba2ba2347d1e9e6f2d4b4013f9491261d8e68e3870d0593  OPL/Liu757/Refit.lean
81ecf239572327a396d2e981dc7b4ba533a40bd641562cfd579d635e38d3c9a1  OPL/Liu757/RefitBill.lean
b7ca420a342af86738934a84c66a1f92270c4a4fef8c56eee52461af943711b9  OPL/Liu757/RefitCoast.lean
c011c65aba9c487adfc8294aed2b5031c3bf0c30e6b42ed37c71f843e6891514  OPL/Liu757/RefitKept.lean
f7aca5bef05abce192957d8abc1d6ea1a11ffa19412103497c0af14d92d3f7ae  OPL/Liu757/RefitPocket.lean
203095bd0a05952c5b9c9d843b5ddff72077629003a30c4f6ca8118feff579c4  OPL/Liu757/RefitReturn.lean
e1823bebee5fca643cd1702f3326430f749f112f5303ede84719a41e85864567  OPL/Liu757/RefitScore.lean
3fb96cc1f58de5bc6c502e04e815117e7a3d32aebb200448fc1589d5f3011cb3  OPL/Liu757/RefitSingle.lean
1024a1605580ec85c7496e0307ef63c7d3bc596e261c6b63578162faa6eaeb2c  OPL/Liu757/RefitWeight.lean
988f99e5e042bb16c4ee04e73d912b77e7e18f8d7c2c8262ef40297074803dca  OPL/Liu757/Refund.lean
17076517fcb9db6fc6bd4848ed6c7e70a22ca1c63dc71327639208e9cd42e06e  OPL/Liu757/Relay.lean
dcebcda81e2ef1c004bd7dc001eb972caa598e192800aa20062620e83ce6ffe4  OPL/Liu757/RelayAlign.lean
885ca9a17356b8c239ebfc271ddfd6adaae7f06e162965764bf4cc6538819a69  OPL/Liu757/RelayCost.lean
8b22fe85861f5b3c4a37e1e3d0c5b867c768c68c3fd07c5a3668ed68c5301872  OPL/Liu757/RelayEnd.lean
1db59533a0986f68c1293f456ad36f8a4c6d9d8ada83e293dbe4fc3300218e80  OPL/Liu757/RelayFinish.lean
13d03aee1fcfe81343f28964d7a48d2918546ab624b79736841b92bf3e3a5826  OPL/Liu757/RelayMint.lean
9b02be5807e1d561abea83d123fcf87733d3670e1cda7d6a2b0f15e09ba81f5a  OPL/Liu757/RelayPrice.lean
397148aee5b0af0eceaac011c451732ba3ca84d6b59c0cf5f470912caa17f414  OPL/Liu757/RelayShift.lean
af99e0d6516ea2182ac8074ee418b852ba70e6607a21b1f7aa7074714b24314e  OPL/Liu757/RelayStage.lean
6431fffe6d90f76ca454f10b8ee8660f41ab044ff5d7dec895c847a7fab0f167  OPL/Liu757/Removal.lean
020a3d25761aada9e3402457808702e17af23c2bf361349c435ecd16483b7358  OPL/Liu757/Repack.lean
4cfce00564ca58593b4116e57a0fcf5d6992db85482fddce08851d3373a313b8  OPL/Liu757/Rewired.lean
2adbaae9579fc1064001440b7ce957b68002b666aaee9b3f899772c54320eebe  OPL/Liu757/Ribbon.lean
76195670bca73b8be5cbc528a591bd5c15980f881f1be9286d90e94518e098ea  OPL/Liu757/Rigging.lean
69830b3ae4baf3272db8ca325bc3314a08a007117698694219f8b351c98aed36  OPL/Liu757/Rim.lean
775eaca5a7c576e007abf41a4f6dfcfdc863d11f80fdf631bc3f3ea52fa910a1  OPL/Liu757/RimCertificate.lean
fd4e65ee4f4c79d3858c9566d169d19aef95587bf4321c76faede0cf40dca33b  OPL/Liu757/RimDark.lean
94f255e8c290470de73e0e11b0a10c6056ce61d0d1a81e17df4256eda568b378  OPL/Liu757/RimPaths.lean
c119c9efac636312c6a5bf00ddf6747357ddf470623fa8c2dbee48e48436fb66  OPL/Liu757/RimWeb.lean
90b1b0c0fac6dc0e4ae916435ff80dd2a3ad91eb70fa7d1bd7c22045856baa87  OPL/Liu757/RimWoven.lean
33ce97b3f7827793c8a2d69b56b84129667bf1da968ef67c1c74c9e7a16fae04  OPL/Liu757/Risk.lean
224be29691c80a56f670b1f2a2cac784f4ed024616c0e1cfe62f7ad1d641c7cd  OPL/Liu757/Rotation.lean
815dcb2ddeb7d266eb17d1aa0e982d52bd621c86ac50b25a6ab82d57b8b065a7  OPL/Liu757/RudderAtom.lean
cfa6b48fead3aff37157f4be2cae2416990c871bc0f64d7e4425fbff3badb6d9  OPL/Liu757/Sail.lean
1d2c1a91803785a0fa5b3a978bc20d028772d6fd4c82b312bf75de551233ef0c  OPL/Liu757/SailTrim.lean
477ad56104bec040ddc5726884ec2932377855ae91a1c2e217ba2033e902e2f3  OPL/Liu757/Schooner.lean
3ff5a53a2b95c9c57bff32176970e375b9de7aeadf85a5f8f33c55a673035bd4  OPL/Liu757/Score.lean
5332461ae5cac0ea891686f2dfb6adb1b1cbc1e68b982518220b64b30b720c48  OPL/Liu757/SeaGlass.lean
9bf5de0ffb62f2b4ac49cf1677ca7c996e49fe5e9c9e2d9039e16e0dc15bf7ed  OPL/Liu757/Seam.lean
ce1805f62609e57e2dc7ba79b3dcf42ce6d4165dfe42315232baa9c24ae311f3  OPL/Liu757/SecondShip.lean
59a56459de038438c2c732fc3f8a481903df6788dd0e0c962209bfa9fc127ecc  OPL/Liu757/SeparateTips.lean
054d05af285a1d33cff832222cd4695a12abb03e7f38d51536080a4061b6751b  OPL/Liu757/Separated.lean
ed3e0fb754ff4f24a4a5e5638304639a8310cb38f313210f08d85146688f475c  OPL/Liu757/Seven.lean
b0205342ec9bf715bb2b9eea4f235fc4e1db39dc05c654cbb54109c5c2d71ea9  OPL/Liu757/Sextet.lean
c8365231270f54c3d8b468bdd52a1902f9ae42fe6b9158cf5eac08424dfe5e83  OPL/Liu757/Shared.lean
f63f54bdd18521076683fc4382e2f59fa51f4f14edd867d1d5809fa0776a5f07  OPL/Liu757/SharpBill.lean
84628d18cb9302fd9daf9f19e8658106937ae876136096fd66058bffeab62bcc  OPL/Liu757/ShelfEquality.lean
bc097032c1854574d8d399173af8f335f84bdbf3c0ae67aadce89de3605f23b2  OPL/Liu757/ShiftDeck.lean
fe1839eb39ffa1ee9eb798b01b5d1cf46d71f772ac48aed92bad0ea8f762fd80  OPL/Liu757/Ships.lean
635bb0020eb92e8708cde9bac371fc9f8e0c783234acc1b3dfb6e260a9b04147  OPL/Liu757/Shoot.lean
1126575ecb60a6e908e8033fbeaa7abcee3f35b52f8506bcdcb68bbf9af72fe7  OPL/Liu757/Shore.lean
460c0250acbcdcd3723e56ff99e3a4e000af1fae33c1fae55160f5d3b3e86517  OPL/Liu757/SimplePrice.lean
79364aa0b063b4ba7134fd725e1cd410d07aa1ebf17acca2d626ca649fad7887  OPL/Liu757/SixLists.lean
c83dbe5412efe6b792476e5981ae79a53d1e130e21a4f18cb54e2082edc73e9f  OPL/Liu757/SixPressure.lean
d0966ae20655e411076b05b69a01a8ca9a3a9c7f9bf520cd5e5eb2f3740cb7cd  OPL/Liu757/Sleeve.lean
506863c0a3c6ba5e360b36624ae49727cfa466c84e81ac06a51bcda330800e9c  OPL/Liu757/SmallSide.lean
884f30138be05f30171f0e09e0bdbf57758a09bde6be6a9a2e39b9121e2c9ce2  OPL/Liu757/Solo.lean
432923884690f9b901cbd629b253213da880c55a4a12d87073e146efe6a12fa9  OPL/Liu757/Sonar.lean
ec4c16e50df08658fac9be00a88d2d70699249ffbe4fe658f2490ff2a8a4be8e  OPL/Liu757/SoundFlag.lean
b9c2337c4acbd9861423f38e56bea2db5f5fcfe9979073fecff6a4e9d235257a  OPL/Liu757/Soundings.lean
f5f473f0516950447ea20e29a166e917e1ed5a05c3f2a76916e43cda4c45dd8a  OPL/Liu757/Sources.lean
628dcd7a0b98ca3777f13e86b3b17befe16e3a2c026c57bfa84a133d5bf00cf8  OPL/Liu757/SparseJoin.lean
f2bb38841ba8488583afc9e8f2baece5b57277a87d477ac0d515a77dbc57788c  OPL/Liu757/Splint.lean
65b306f71e8cad4a4d08a5025f67b191a9a81505381e8ccde58666795e4abbcc  OPL/Liu757/SplitArm.lean
a10505fa56dc5ed778f6845773cbdc337133c5f057db36e34dd7e492f933e811  OPL/Liu757/SplitCost.lean
d5b1b523a7a8eddc1040a6ae826a93640211accb42c015732edf01e3bde093d6  OPL/Liu757/SpokeRail.lean
d8941c6a9621808aba2acd59c44432c2d5102d4a3823e288670d2b6173ef7396  OPL/Liu757/Sprig.lean
4aeb8fa00cc369e994c6c6f4bc0e59b0faea037d73be1504a0b679e1e1bfdaec  OPL/Liu757/SprigCost.lean
fe9c89638350af9a8b1e1e6ac4add2d033e37d29195a4812116d7f336c3cc32c  OPL/Liu757/SprigFinal.lean
0ef1d1a546639632d21599925157df51bb70953efebebfa09b9acd30a3f127fe  OPL/Liu757/SprigLabel.lean
0d84a581094e843ac9d4f1c9227338ae325dba26d201c8aeb543a4303637ca24  OPL/Liu757/SprigRate.lean
7f38641c7c39868e8ce8bc6eac7f947415d521eb9a429ae369e078a918d25611  OPL/Liu757/Sprout.lean
a24ca2ea1d867b68951b4e54a2bbb8ef5be0644082e28d4d3aed340af0f23222  OPL/Liu757/Spur.lean
60caae63f9676ecea8af99ddd51e0c913da8b3636b9c686cd2d50d724f8c20e6  OPL/Liu757/Spyglass.lean
e4e4b3c899a5605b31c4dc057fef4854eb47a9ec97ecc4ba73934c5315e790d6  OPL/Liu757/Squeeze.lean
a29b2a7427fbebc1de188a3f4cc83e36f88120ff1c20ba23752870b58a5be9ae  OPL/Liu757/Stalk.lean
93b5e2b47db5fabf7727ddd29bd842d5f353423fb0ecb0c8f11f00018b7603dc  OPL/Liu757/Sting.lean
3707c2ddcddb931d3e829b681d7f3691e99b429db2c067d60f3636c799423516  OPL/Liu757/Stitch.lean
f5035bf54346ec409d7b8d8f6a7ebc1d3b749b622c2e4c163d32d5da0b81ff84  OPL/Liu757/Straits.lean
2381fba13f4b334ad5521ba548c2855565d262ab7f6c130cedf7770e4129431b  OPL/Liu757/Strict.lean
1cf76b2eb84e27464ab62ff166e1cba0b642ac465fb67377dc57f1107ee151cc  OPL/Liu757/StrictHall.lean
94f92787a8acd6ebe2b857d9b64437b8248818b1ca5502b930228f770b6ee6c7  OPL/Liu757/StrongRim.lean
373ed933763a4b766834ae5f44a4b07cb8a27787ccf3d6b9c54cf677364a92f5  OPL/Liu757/Stub.lean
98f4b63d933cdb4e1dd480c2c49a79611d791b0699eb50432a5ae4392e9d9d11  OPL/Liu757/Surcharge.lean
56fc0816276c96507cb3f86504ec11c915d8218a1d0d7b0c5e052fd651c3e162  OPL/Liu757/Swell.lean
b91da28917533a3e30e746368cf307794134b34f569e7e8fd94f450f19125b51  OPL/Liu757/Swells.lean
88d057d7e629d9c2da679755d36ecd4994f553f4277ff76a85596927fb5ec41a  OPL/Liu757/Switch.lean
ab0e9e094dc0a70d12240a008ba6313174a6a8234c822420a69879c266ee8806  OPL/Liu757/Table.lean
cf3f57e54fe88641264690a5d0ce2dd8309823910248a4a7e3e6cbe5357950c6  OPL/Liu757/TallShips.lean
0dbba68fb5c6e031598de89174054eef8cfc9fa9c546b11e08cef75377b2bcd8  OPL/Liu757/Terminals.lean
952a1c57393d1be959b2de4a37cce93815bf8359e7e2f73278a6efef54f18818  OPL/Liu757/ThinStem.lean
80a799540c034bc429546151a0edf5ce36e11eae1df40df5f8f53ed237bf77eb  OPL/Liu757/ThinTips.lean
dd292c4de2bb04ed62b83b7a4ccdedabd02fd883d336f41bc96754fb0bbce3ab  OPL/Liu757/Thirds.lean
345754328dd9244a6487f5719e9af5d8f61eed4bfbac50ae516778300fc08271  OPL/Liu757/Three.lean
9a936827bfbdb92b1813a81ab22089cdc201e26fa6f3ba76a449977165cdb356  OPL/Liu757/ThreeEyes.lean
97256c063b91403a4d2696bdc45d5cb909707b1453f0ffe18d2cf1b585e5ad2f  OPL/Liu757/Tide.lean
4f094b6ee3ecd6dc27147164ffe803b6f1511add23e6d1d560f32d6217969a9c  OPL/Liu757/TightBack.lean
d2a4c2a534d080117cf83411657cd68b7274fd2cc806cb2b050ef69c357d8b78  OPL/Liu757/Tiller.lean
e003710392eb12709c207e436a40a3cc64366fad59bce9a55acbd4dc0cf48be0  OPL/Liu757/Timber.lean
9bb5b07be6d9fb9824551a248744630b50ba0dec5358cb5231b093ada689f877  OPL/Liu757/Touch.lean
ffa7a0e4bbd8ee611f4cfcc5a960363ce4006ce4373810a1ccc3211f515f4a6b  OPL/Liu757/TowLine.lean
072e262383c6b4508fdf734809666e5b049c6a05c3a70755ade7622e3c327047  OPL/Liu757/Towboat.lean
489871c55718e912a276bcfbe5dd87fec92c3a481e4b1b34b9d11d016039693c  OPL/Liu757/Transfer.lean
8a4d543bcd431a717f4b462a93c9969de0142e269a16c525390dbd97ac52110f  OPL/Liu757/Transit.lean
a50ac1b55703d0a15e17004644257330310739a29f243eb21f32b29b2a33eb9b  OPL/Liu757/TrioRows.lean
727e711658247ba07dfcfd48560061c007b38a9053950309056b15d0fad5993a  OPL/Liu757/TriplePrice.lean
e25fcc61eb3187cc6215b3327edbaaaae5f6461b1db87139e5e87a21559c0621  OPL/Liu757/TripleProof.lean
44b0c26208e5b19fa673929fb3524580c60a6b7bcb3808be5af411641884e040  OPL/Liu757/TripletRide.lean
44e529d89616632048f271f2bb7c7e8daaf6abeb2b8e502abbb6d7386c314a81  OPL/Liu757/Tripod.lean
86914cf823ccb146117f57968f01f97798f3d2443e1903222e9adc53aa282805  OPL/Liu757/TwinFans.lean
cf57a3e34f8a07de612723e8b3472724d2f49ee7f7dfa0e6d16ab5e4c6c9f278  OPL/Liu757/TwinRacks.lean
c469ff1062ae638817a796f2a48b722faeb7c93d0f99efad87005a6a70d44504  OPL/Liu757/TwinSharp.lean
2f846665f7ee9b1e3d47b5fbc56256f2c40d95139102fc708d596f5668064c63  OPL/Liu757/TwoSaves.lean
e347ed880156e36d7f9065b2c2358eab42b634c035ce4e6e78543aa4b23b1d68  OPL/Liu757/TwoShores.lean
09f40cdc329b62fb49068f023a0ecc71807c4b2074d26c37c11e0baf91bf62f7  OPL/Liu757/Unclasp.lean
4f1e0968fd7d9a5009317eabf69fe6b5c32f992e1c9930a421a082bfe3fd562d  OPL/Liu757/Unmark.lean
e213a300c03412aa4c109596feb5306f53fee9981da346e541de1f1e4f6a4fc1  OPL/Liu757/Unroll.lean
8045b9ed2276e05ceb8da38177658a754fbb46777e3d53d5a1ed8e0cf07642df  OPL/Liu757/Vault.lean
ac84cdc75b0578ecd064d9a60cd9ea2256ce4d96abf80b4d8c758c26f9dd7e04  OPL/Liu757/VaultJoint.lean
06e04edf44baa7a4e9bdaf184e29468bcaf6f91c300bc0c6dad8248ea6819bf0  OPL/Liu757/VaultMeter.lean
a08c539b19b39694f622936968cd9050cb6418fbe2012aae9e619f6fb40787ed  OPL/Liu757/VaultPair.lean
831be2b4b936fdf67657efe5623b35fbd7ce412772aec45c83aff355c4cd0548  OPL/Liu757/VaultWhole.lean
142d3d22ae94ee6e8a69b2b18b58eb2a2b8f74d5e3c488c9369a1af8baa4c8a1  OPL/Liu757/VertexLedger.lean
084b6094ccba61842fccd81ecb8c117c080e0f02d7fade0191e9d94e31d0503f  OPL/Liu757/Voyage.lean
97407f5f5fe09f1e8ad1464ea5e8f9b2d3c88c1436a06a49cf288a1c57949343  OPL/Liu757/VoyagePrice.lean
be0b9d87c5fe2ff3774c8e3a421dbf9ad8c47898d66f3a3138ade1a31cab0f8f  OPL/Liu757/WatchLamps.lean
1c36f9802c781dd51a5559f449b3d7fe391fa652a7a7f37f50d68c3c244e8e39  OPL/Liu757/Watermark.lean
f5981cd28612b9d72b3bf86f37bcb53010cb986a87d6fee502ee12a247b8d85e  OPL/Liu757/WeakBlocks.lean
77b673af41d0aaaa2cf82118c8756db8b3e14c4a3b8c59c608686d84c2aeee9a  OPL/Liu757/Wharf.lean
535956a6aeb829e47f50ec5e1cf57218d0f2ecc9b1249761705645b60f1f3b1d  OPL/Liu757/WharfBill.lean
f8d1a9fdacc35199d3563fc54bec14216f4fbc6c3a703c9220aa1175c752f761  OPL/Liu757/Wheel.lean
f65cc949007a231714eaad56e5a3e1b74541bd370f14d146deeda37b1ec6278c  OPL/Liu757/WheelExclusion.lean
fe51af7f2dd5e670799b847f7db078be9b698f20e75b604ca8cd7b7caa9ba8e8  OPL/Liu757/Wick.lean
848eb135447b25a466bb73f4b2a80df1136ac1fa08e44135d2518fed65d0c69d  OPL/Liu757/Wide.lean
5e9e1a5cc6ce6008b55268a507332065f649108a48de024edcfa73ba50f0f983  OPL/Liu757/WideFaces.lean
5e6091ab01ff32d50e40faf7c5bffa904153428eec6a1ee4f905fb527f35923a  OPL/Liu757/WideRead.lean
26a309794e7b2336c60430f0dd45100ff9e574791b525bd991de4fc9fd7ed923  OPL/Liu757/Yards.lean"""


if __name__ == "__main__":
    main()
