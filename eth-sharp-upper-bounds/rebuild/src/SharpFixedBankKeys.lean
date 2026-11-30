import SharpFixedTruthTable

namespace SharpETH.Fixed.NativeTable
open Classical
noncomputable section

/-- Computable lexicographic enumeration, independently of Fintype.equivFin. -/
def masks : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (masks n).map (false :: ·) ++ (masks n).map (true :: ·)

theorem masks_length (d : ℕ) : (masks d).length = 2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [masks,List.length_append,List.length_map,ih,pow_succ]
    omega

theorem mem_masks (d : ℕ) (x : List Bool) : x ∈ masks d ↔ x.length = d := by
  induction d generalizing x with
  | zero => simp [masks]
  | succ d ih =>
    cases x with
    | nil => simp [masks]
    | cons b bits => cases b <;> simp [masks,ih]

theorem masks_nodup (d : ℕ) : (masks d).Nodup := by
  induction d with
  | zero => simp [masks]
  | succ d ih =>
    rw [masks,List.nodup_append]
    refine ⟨ih.map (by intro x y h; exact List.cons.inj h |>.2),
      ih.map (by intro x y h; exact List.cons.inj h |>.2),?_⟩
    intro x hx y hy neq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    simp at neq

def bankKey (B : ℕ) (id b : List Bool) : List Bool :=
  id ++ b ++ List.replicate (B-b.length) false

theorem injective_fixed_key {B w d : ℕ} {id id' x y : List Bool}
    (hi : id.length = w) (hj : id'.length = w)
    (hx : x.length = d) (hy : y.length = d)
    (eq : bankKey B id x = bankKey B id' y) : id = id' ∧ x = y := by
  have one := congrArg (List.take w) eq
  have two := congrArg (fun z => (z.drop w).take d) eq
  have first (p b : List Bool) (h : p.length = w) :
      (bankKey B p b).take w = p := by
    rw [←h,bankKey,List.append_assoc,List.take_left]
  have second (p b : List Bool) (h : p.length = w) (hb : b.length = d) :
      ((bankKey B p b).drop w).take d = b := by
    rw [←h,bankKey,List.append_assoc,List.drop_left,←hb,List.take_left]
  exact ⟨(first id x hi).symm.trans (one.trans (first id' y hj)),
    (second id x hi hx).symm.trans (two.trans (second id' y hj hy))⟩

def scan (key : List Bool) (rows : List (List Bool × Bool)) : List Bool :=
  rows.flatMap (fun r => if key=r.1 then [r.2] else [])

theorem scan_single (key : List Bool) (rows : List (List Bool × Bool)) (v : Bool)
    (distinct : (rows.map Prod.fst).Nodup) (hit : (key,v) ∈ rows) :
    scan key rows = [v] := by
  induction rows with
  | nil => simp at hit
  | cons row tl ih =>
    have no := List.nodup_cons.mp (show (row.1 :: tl.map Prod.fst).Nodup from distinct)
    rcases List.mem_cons.mp hit with eq | rest
    · subst row
      have blank : scan key tl = [] := by
        unfold scan
        apply List.flatMap_eq_nil_iff.mpr
        intro p hp
        have ne : key ≠ p.1 := fun e=>no.1 (List.mem_map.mpr ⟨p,hp,e.symm⟩)
        simp [ne]
      simp [scan,show (List.flatMap (fun r : List Bool × Bool => if key=r.1 then [r.2] else []) tl)=[] from blank]
    · have ne : key ≠ row.1 := fun e=>no.1 (List.mem_map.mpr ⟨(key,v),rest,e⟩)
      simpa only [scan,List.flatMap_cons,if_neg ne,List.nil_append] using ih no.2 rest

#print axioms masks_length
#print axioms mem_masks
#print axioms masks_nodup
#print axioms injective_fixed_key
#print axioms scan_single
end
end SharpETH.Fixed.NativeTable


