import Paper7.NativeDfsComparedFields
import Paper7.NativePhysicalStreamFile

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeBinary
open Paper7.NativeDfsControl.Files
open Paper7.NativePhysicalSlots.Stream
open Paper7.NativeDfsNetwork.Directory.Creation.Assemble
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat
open Paper7.PermissionBareRecordRelation

structure Row where
  n : ℕ
  H : Finset (Fin n)
  C : Finset (Fin n)

def bits {n : ℕ} (F : Finset (Fin n)) : List Bool := List.ofFn (fun i=>decide (i∈F))
def Row.input (r : Row) := pair (bits r.H) (bits r.C)
def Row.body (r : Row) := bits r.H ++ bits r.C

private def width : Term 1 := .var 0
private def limit : Term 1 := (width.plus width).plus (.constant 1)
private def subsetRel : Rel 1 :=
  .not (.ex width (.and (.read index) (.not (.read (width.up.plus index)))))
private def plan : Plan 1 := switch subsetRel (literal [true]) (literal [false])

theorem subset_rel (r : Row) :
    subsetRel.holds (fun _ : Fin 1=>r.n) (memory r.body) (2*r.n+1) ↔ r.H ⊆ r.C := by
  let v := fun _ : Fin 1=>r.n
  have len : r.body.length=2*r.n := by simp [Row.body,bits,Nat.two_mul]
  have left (j : ℕ) (hj : j<r.n) :
      memory r.body j=decide ((⟨j,hj⟩:Fin r.n)∈r.H) := by
    have b : j<r.body.length := by omega
    rw [memory_at r.body ⟨j,b⟩]
    change (bits r.H ++ bits r.C)[j]'b = _
    rw [List.getElem_append_left (by simpa [bits] using hj)]
    simp [bits]
  have right (j : ℕ) (hj : j<r.n) :
      memory r.body (r.n+j:ℕ)=decide ((⟨j,hj⟩ : Fin r.n)∈r.C) := by
    have b : r.n+j<r.body.length := by omega
    rw [memory_at r.body ⟨r.n+j,b⟩]
    change (bits r.H ++ bits r.C)[r.n+j]'b = _
    rw [List.getElem_append_right (by simp [bits])]
    simp [bits]
  change ¬(∃ j<r.n, (j < 2*r.n+1 ∧ memory r.body j = true) ∧
    ¬(r.n+j<2*r.n+1 ∧ memory r.body (r.n+j:ℕ)=true)) ↔ _
  constructor
  · intro ok i hi
    by_contra! no
    exact ok ⟨i.val,i.isLt,⟨by omega,by rw [left i.val i.isLt];simp [hi]⟩,
      fun hit=>no (by
        have hm : memory r.body (r.n+i.val:ℕ)=true := by simpa only [Nat.cast_add] using hit.2
        rw [right i.val i.isLt] at hm
        exact of_decide_eq_true hm)⟩
  · rintro ok ⟨j,hj,h,miss⟩
    apply miss
    refine ⟨by omega,?_⟩
    rw [right j hj]
    exact decide_eq_true (ok (by simpa [left j hj] using h.2))

/-- Real compact clause-heart test. Scans only the two measured masks; neither
the match bit nor its truth is supplied by the caller. -/
theorem actual_subset : Prints Row.input (fun r=>[decide (r.H⊆r.C)]) := by
  classical
  let v := fun r : Row => fun _ : Fin 1=>r.n
  have first : Prints Row.input (fun r : Row=>bits r.H) := fst_ _ _
  have named : Prints Row.input (fun r : Row=>tally r.n) :=
    first.length_.congr (fun r=>by simp [bits])
  have body : Prints Row.input Row.body := joined _ _
  have prep := frame Row.input (by decide : 1≤252) v Row.body (fun _=>named) body
  obtain ⟨D,o,f,A,e,clk,out⟩ := physical (by decide:1≤252) (.empty:Family 1) plan limit limit
  apply prep.raw clk
  intro r
  have run_ := out (v r) r.body (show 0<limit.eval (v r) by
    change 0<r.n+r.n+1;omega)
  apply run_.trans
  simp only [Family.rows,rows,plan,switch_,literal_]
  change (if subsetRel.holds (v r) (memory r.body) (r.n+r.n+1) then [true] else [false]) = _
  rw [←Nat.two_mul,subset_rel]
  by_cases q:r.H⊆r.C <;> simp [q]

#print axioms actual_subset
end ETHSharpOuter.SparseDfs.Flower


