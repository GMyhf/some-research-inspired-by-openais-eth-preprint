import Paper7.PermissionBareRecordRelation
import Paper7.CircuitLanguageResidueSlices
import Paper7.NativeBinaryCopy
import Paper7.QuadraticVerifierPhysicalReplayFamily

/-! One simultaneous update of a finite RAM image. All formulas read
the old image, including during false trials. The program computes a
disjoint image and copies it back before starting the next cycle. -/
namespace Paper7.NativeDfsControl
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Flat Interpreter BooleanTree
open CircuitLanguages.Preparation PermissionBareRecordRelation
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

def cycle (n:Term k) (r:Rel (k+1)):Family k:=
  .seq (ResidueSlices.paint n n (r.compile n.up)) (copyTemplate n n (.constant 0))

theorem depends (r:Rel k) (v:Fin k→ℕ) (m m':ℤ→Bool) (N:ℕ)
    (eq_:∀i:Fin N,m i.val=m' i.val):r.holds v m N ↔ r.holds v m' N:=by
  induction r with
  | pure_ t=>rfl
  | read a=>
    change (a.eval v<N ∧ m (a.eval v)=true) ↔ _
    by_cases h:a.eval v<N
    · simp only [Rel.holds,h,true_and,eq_ ⟨a.eval v,h⟩]
    · simp only [Rel.holds,h,false_and]
  | not p h=>exact not_congr (h v)
  | and p q hp hq=>exact and_congr (hp v) (hq v)
  | or p q hp hq=>exact or_congr (hp v) (hq v)
  | ex u p ih=>
    simp only [Rel.holds]
    exact exists_congr (fun j=>and_congr_right (fun _=>ih (extend v j)))

theorem update (n:Term k) (r:Rel (k+1)) (v:Fin k→ℕ) (m:ℤ→Bool) (i:Fin (n.eval v)):
    rows 0 m ((cycle n r).rows v) i.val=true ↔ r.holds (extend v i.val) m (n.eval v):=by
  let f:=r.compile n.up
  let first_:=ResidueSlices.paint n n f
  let mid:=rows 0 m (first_.rows v)
  have means (j:ℕ):PermissionExposedPackingFormula.Means f (extend v j) m (n.eval v) (r.holds (extend v j) m (n.eval v)):=by
    simpa only [Term.lifted] using r.compiled n.up (extend v j) m
  obtain ⟨set_,_⟩:=ResidueSlices.painted n n f v m (fun j _=>(means j).1)
  have right:=copy_value (n.eval v) (n.eval v) 0 mid (Or.inr (by omega))
  simp only [view_ofFn,Nat.zero_add] at right
  have at_:=congrFun (List.ofFn_injective right) i
  change rows 0 m (first_.rows v++(copyTemplate n n (.constant 0)).rows v) i.val=true ↔ _
  rw [rows_append,copy_template]
  exact (at_.trans (set_ i)) ▸ (means i.val).2

def vector (N:ℕ):=Fin N→Bool
def load {N:ℕ} (x:vector N) (z:ℤ):Bool:=
  if h:0≤z ∧ z.toNat<N then x ⟨z.toNat,h.2⟩ else false
theorem loaded {N:ℕ} (x:vector N) (i:Fin N):load x i.val=x i:=by
  simp [load,i.isLt]
noncomputable def advance (n:Term k) (r:Rel (k+1)) (v:Fin k→ℕ) (x:vector (n.eval v)):vector (n.eval v):=by
  classical
  exact fun i=>decide (r.holds (extend v i.val) (load x) (n.eval v))
theorem advance_at (n:Term k) (r:Rel (k+1)) (v:Fin k→ℕ) (x:vector (n.eval v)) (i:Fin (n.eval v)):
    advance n r v x i=true ↔ r.holds (extend v i.val) (load x) (n.eval v):=by
  classical
  simp [advance]

theorem iterated (n:Term k) (r:Rel (k+1)) (v:Fin k→ℕ) (m:ℤ→Bool) (t:ℕ) (i:Fin (n.eval v)):
    iterateRows ((cycle n r).rows v) m t i.val=(advance n r v)^[t] (fun j=>m j.val) i:=by
  induction t generalizing i with
  | zero=>rfl
  | succ t h=>
    rw [Function.iterate_succ_apply',iterateRows]
    apply Bool.eq_iff_iff.mpr
    rw [update,advance_at]
    exact depends _ _ _ _ _ (fun j=>(h j).trans (loaded _ j).symm)

theorem physical (n:Term k) (r:Rel (k+1)):∃C d:ℕ,∀(v:Fin k→ℕ) (N:ℕ),(∀i,v i≤N)→
    ∀(h:0<n.eval v) (p:ℕ) (m:ℤ→Bool),m 0=false→
    (∀j<p,(advance n r v)^[j+1] (fun i=>m i.val) ⟨0,h⟩=false)→
    (advance n r v)^[p+1] (fun i=>m i.val) ⟨0,h⟩=true→
    ∃t,t≤(p+2)*(C*(N+1)^d) ∧ Outcome (cycle n r) v m t (C*(N+1)^d)
      (iterateRows ((cycle n r).rows v) m (p+1)):=by
  obtain ⟨C,d,rep⟩:=uniform (cycle n r)
  refine ⟨C,d,?_⟩;intro v N bound h p m initial more stop
  exact rep v N bound p m initial (fun j hj=>(iterated n r v m (j+1) ⟨0,h⟩).trans (more j hj))
    ((iterated n r v m (p+1) ⟨0,h⟩).trans stop)

end Paper7.NativeDfsControl
#print axioms Paper7.NativeDfsControl.update
#print axioms Paper7.NativeDfsControl.physical
