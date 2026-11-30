import Paper7.NativeDfsArchiveKeys
import Paper7.NativeDfsComparedFields

/-! Test agreement on all the allowed coordinates by reading the actual
visibility mask and the two supplied bit streams in their original order. -/
noncomputable section
namespace Paper7.NativeScheduleMembership.Physical
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Parts
open NativeDfsNetwork.Directory.Creation.Assemble
open NativePhysicalSlots.Stream NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBareRecordRelation

def allowed {n} (mask x y : Fin n→Bool) : Prop := ∀i,mask i=true→x i=y i

def atBit (s : Span k) : Rel (k+1) := .read (s.start.up.plus index)

theorem atBit_read {s : Span k} {v : Fin k→ℕ} {mem : ℤ→Bool} {cap n : ℕ} {f : Fin n→Bool}
    (h : Has s v mem cap (List.ofFn f)) (i : Fin n) :
    (atBit s).holds (extend v i.val) mem cap ↔ f i=true := by
  have fit := h.room
  have view_ := h.view_
  simp only [List.length_ofFn] at fit view_
  have get := view_field mem (s.start.eval v) n f view_ i
  change mem (s.start.eval v+i.val : ℕ)=f i at get
  change (_<cap ∧ mem _=true) ↔ _
  simp only [Term.plus,Term.eval,Bin.eval,Term.lifted,index_value]
  rw [and_iff_right (by have := i.isLt;omega : s.start.eval v+i.val<cap),get]

def checked (m x y : Span k) : Rel k :=
  .not (.ex m.size (.and (atBit m) (.not (Archive.same (atBit x) (atBit y)))))

theorem checked_ok {m x y : Span k} {v : Fin k→ℕ} {mem : ℤ→Bool} {cap n : ℕ} {vis a b : Fin n→Bool}
    (hm : Has m v mem cap (List.ofFn vis)) (hx : Has x v mem cap (List.ofFn a))
    (hy : Has y v mem cap (List.ofFn b)) :
    (checked m x y).holds v mem cap ↔ allowed vis a b := by
  change (¬∃j<m.size.eval v,_ ∧ ¬_) ↔ _
  have sz := hm.length_
  simp only [List.length_ofFn] at sz
  rw [sz]
  have eq (j : Fin n) : (Archive.same (atBit x) (atBit y)).holds (extend v j.val) mem cap ↔ a j=b j := by
    rw [Archive.agrees,atBit_read hx j,atBit_read hy j];exact Bool.eq_iff_iff.symm
  constructor
  · intro h j vis_
    by_contra diff
    exact h ⟨j.val,j.isLt,(atBit_read hm j).mpr vis_,fun p=>diff ((eq j).mp p)⟩
  · rintro h ⟨j,hj,z,diff⟩
    exact diff ((eq ⟨j,hj⟩).mpr (h ⟨j,hj⟩ ((atBit_read hm ⟨j,hj⟩).mp z)))

structure Job where
  n : ℕ
  mask : Fin n→Bool
  a : Fin n→Bool
  b : Fin n→Bool

def Job.source (u : Job) := pair (List.ofFn u.mask) (List.ofFn u.a++List.ofFn u.b)
def Job.result (u : Job) := @decide (allowed u.mask u.a u.b) (Classical.propDecidable _)

theorem low_agreement : Prints Job.source (fun j=>[j.result]) := by
  let m := first source
  let x := (second source).take m.size
  let y := (second source).drop m.size
  let chk := checked m x y
  let body := switch chk (literal [true]) (literal [false])
  apply primitive _ _ (tagged source body)
  intro z
  let raw := z.source
  let N := raw.length
  have src := pair_within (original raw) (N+1) (N+1) (Nat.lt_succ_self _) (Nat.lt_succ_self _) body
  have h := src.2.2.split m.size (show m.size.eval _=(List.ofFn z.a).length by
    rw [src.2.1.length_];simp)
  have verdict := checked_ok (src.2.1.raise (Nat.le_succ N)) (h.1.raise (Nat.le_succ N))
    (h.2.raise (Nat.le_succ N))
  apply src.1.trans
  change text_ _ _ _ (switch (checked m x y) (literal [true]) (literal [false])) _=_
  rw [switch_,literal_,literal_]
  by_cases good : allowed z.mask z.a z.b
  · rw [if_pos (verdict.mpr good)];simp [Job.result,good]
  · rw [if_neg (fun p=>good (verdict.mp p))];simp [Job.result,good]

end Paper7.NativeScheduleMembership.Physical
