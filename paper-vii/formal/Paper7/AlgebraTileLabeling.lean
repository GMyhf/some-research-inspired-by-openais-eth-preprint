import Paper7.AlgebraPacketTiles

/-! Construct the exact tile coordinates from arbitrary actual group
labels and sparse physical slots. Tile bases and measurement indices are
the remainder and quotient of the physical column slot. -/

namespace Paper7.NativeTiles

open NativePackets Fintype

variable {a B d groups : ℕ} (P : Layout a B)

private noncomputable def fiberEquiv {X Y : Type} [Fintype X] [DecidableEq Y] (f : X→Y) :
    ((y : Y) × Fin (Fintype.card {x:X // f x=y})) ≃ X :=
  (Equiv.sigmaCongrRight (fun y => (Fintype.equivFin {x:X // f x=y}).symm)).trans (Equiv.sigmaFiberEquiv f)

def base (j : ℕ) (d : ℕ) : Fin (2^(d+1)) := ⟨j%2^(d+1),Nat.mod_lt _ (by positivity)⟩

noncomputable def ofGroups (row : (p : Fin B)→Fin (P.rows p)→Fin groups) (col : (p : Fin B)→Fin (P.cols p)→Fin groups)
    (d : ℕ) : TileMap P d groups := by
  classical
  let O (p:Fin B) (g:Fin groups) := {j:Fin (P.cols p) // col p j=g}
  let b (p:Fin B) (g:Fin groups) (j:O p g) := base (P.colSlot p j.val).val d
  let C (p:Fin B) (g:Fin groups) (r:Fin (2^(d+1))) := {j:O p g // b p g j=r}
  let fetch (p:Fin B) (g:Fin groups) (r:Fin (2^(d+1))) := (Fintype.equivFin (C p g r)).symm
  let cAt (p:Fin B) := (Equiv.sigmaCongrRight (fun g:Fin groups => fiberEquiv (b p g))).trans (Equiv.sigmaFiberEquiv (col p))
  refine {
    rows := fun p g => Fintype.card {i:Fin (P.rows p) // row p i=g}
    cols := fun p g r => Fintype.card (C p g r)
    rowAt := fun p => fiberEquiv (row p)
    colAt := cAt
    indices := fun p g r => ⟨fun j => (P.colSlot p (fetch p g r j).val.val).val / 2^(d+1),?_⟩
    physical := fun p g r j => ?_ }
  · intro x y h
    apply (fetch p g r).injective; apply Subtype.ext; apply Subtype.ext; apply P.col_inj p; apply Fin.ext
    have hx := congrArg Fin.val (fetch p g r x).property
    have hy := congrArg Fin.val (fetch p g r y).property
    change (P.colSlot p _).val % 2^(d+1)=r.val at hx hy
    have ex := Nat.mod_add_div (P.colSlot p (fetch p g r x).val.val).val (2^(d+1))
    have ey := Nat.mod_add_div (P.colSlot p (fetch p g r y).val.val).val (2^(d+1))
    change (P.colSlot p (fetch p g r x).val.val).val / 2^(d+1)=_ at h
    rw [hx,h] at ex; rw [hy] at ey; exact ex.symm.trans ey
  · let t := (P.colSlot p (fetch p g r j).val.val).val
    have e := congrArg Fin.val (fetch p g r j).property
    change t%2^(d+1)=r.val at e
    change t=r.val+2^(d+1)*(t/2^(d+1))
    rw [←e,Nat.mod_add_div]

#print axioms ofGroups

end Paper7.NativeTiles
