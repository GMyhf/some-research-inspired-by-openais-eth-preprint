import Paper7.MainGreedyHashRound
import Paper7.MainGreedyHashCompare
import Paper7.MainGreedyHashPolynomials
import Mathlib.Data.Fintype.EquivFin

/-! Instantiate the search on the original CNF. Its only counting input is
an ordinary unweighted common-zero computation on the candidate sparse
F₂ polynomials; the signed/marked answer is entirely absent from the
preparation. -/
noncomputable section
namespace Paper7.MainGreedy
open DefinitionalCNF

abbrev Assignment (n:ℕ):=Fin n→Bool
noncomputable def labels (n:ℕ):Assignment n ≃ Fin (2^n):=Fintype.equivFinOfCardEq (by simp [Assignment])
def cube (n:ℕ):List (Assignment n):=(List.finRange (2^n)).map (labels n).symm
@[simp] theorem cube_length (n:ℕ):(cube n).length=2^n:=by simp [cube]
theorem cube_all {n:ℕ} (x:Assignment n):x∈cube n:=List.mem_map.mpr ⟨labels n x,List.mem_finRange _,Equiv.symm_apply_apply ..⟩
theorem cube_nodup (n:ℕ):(cube n).Nodup:=(List.nodup_finRange _).map (labels n).symm.injective

def compiled {n m:ℕ} (C:Fin m→Clause (Fin n)) (A:List (Row m)):=A.map (equation C)
def zeroPred {n:ℕ} (systems:List (SparsePoly n)) (x:Assignment n):Bool:=systems.all (fun f=>decide (eval x f=0))
def unweighted {n:ℕ} (systems:List (SparsePoly n)):ℕ:=((cube n).filter (zeroPred systems)).length

theorem evaluates {n m:ℕ} (C:Fin m→Clause (Fin n)) (A:List (Row m)) (x:Assignment n):
    zeroPred (compiled C A) x=meets (violation C) A x:=by
  simp only [zeroPred,compiled,List.all_map,meets];apply congrArg (fun f=>A.all f);funext r
  change decide (eval x (equation C r)=0)=_
  rw [equation_value];cases parity (violation C x) r <;>decide

theorem unweighted_count {n m:ℕ} (C:Fin m→Clause (Fin n)) (A:List (Row m)):
    unweighted (compiled C A)=(alive (cube n) (violation C) A).length:=by
  unfold unweighted alive;congr 1;apply List.filter_congr;intro x _;exact evaluates C A x

theorem satisfaction {n:ℕ} (F:CNF (Fin n)) (x:Assignment n):
    model (violation F.get) x=true ↔ Holds F x:=by
  rw [model_iff];change (∀i,(!(clauseValue x (F.get i)))=false)↔_
  simp only [Bool.not_eq_false'];constructor
  · intro h c hc;obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp hc;exact h ⟨i,hi⟩
  · intro h i;exact h _ (List.get_mem ..)

def picked {n m:ℕ} (C:Fin m→Clause (Fin n)) (counter:List (SparsePoly n)→ℕ) (p:ℕ) (A:List (Row m)):Stage m:=
  stream (bitVisit (n+1) (fun r=>counter (compiled C (r::A)))) p [] ⟨none,0⟩

theorem picked_spec {n m:ℕ} (C:Fin m→Clause (Fin n)) (counter:List (SparsePoly n)→ℕ)
    (exact_:∀S,counter S=unweighted S) (p:ℕ) (A:List (Row m)):
    picked C counter p A=search p (fun r=>(alive (cube n) (violation C) (r::A)).length):=by
  have same:(fun r=>counter (compiled C (r::A)))=fun r=>(alive (cube n) (violation C) (r::A)).length:=by
    funext r;rw [exact_,unweighted_count]
  rw [picked,same,bit_search]
  intro r _;have h:(alive (cube n) (violation C) (r::A)).length≤2^n:=(List.length_filter_le ..).trans_eq (cube_length n)
  exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))

structure Result (m:ℕ) where
  systems:List (Row m)
  calls:ℕ

def construct {n m:ℕ} (C:Fin m→Clause (Fin n)) (counter:List (SparsePoly n)→ℕ) (p:ℕ) (A:List (Row m)):ℕ→Result m
  | 0=>⟨A,0⟩
  | j+1=>let last:=construct C counter p A j
         let selected_:=picked C counter p last.systems
         ⟨(selected_.best.getD ([],0)).1::last.systems,last.calls+selected_.calls⟩

theorem built {n m:ℕ} (C:Fin m→Clause (Fin n)) (counter:List (SparsePoly n)→ℕ)
    (exact_:∀S,counter S=unweighted S) (p:ℕ) (A:List (Row m)) (j:ℕ) (pos:0<m):
    (construct C counter p A j).systems=freeze (cube n) (violation C) p A j ∧
      (construct C counter p A j).calls=j*(2*m)^p:=by
  induction j with
  | zero=>simp [construct,freeze]
  | succ j ih=>
    simp only [construct,ih.1,ih.2,picked_spec C counter exact_,freeze,next,chosen]
    refine ⟨trivial,?_⟩
    rw [Nat.add_one_mul j ((2*m)^p)]
    exact congrArg (j*(2*m)^p+·) ((selected (p:=p) (fun r=>(alive (cube n) (violation C)
      (r::freeze (cube n) (violation C) p A j)).length) pos).2.2.2)

theorem original {n:ℕ} (F:CNF (Fin n)) (counter:List (SparsePoly n)→ℕ)
    (exact_:∀S,counter S=unweighted S) (p:ℕ) (A:List (Row F.length)) (pos:0<F.length) (vars:0<n)
    (distance:∀x,meets (violation F.get) A x=true→¬Holds F x→F.length≤p*hits (violation F.get x)):
    let output:=construct F.get counter p A (3*n)
    ((cube n).filter (zeroPred (compiled F.get output.systems)))=(cube n).filter (model (violation F.get)) ∧
      (∀x,zeroPred (compiled F.get output.systems) x=true ↔ Holds F x) ∧ output.calls=3*n*(2*F.length)^p:=by
  let v:=violation F.get
  have d (x) (hx:x∈bad (cube n) v A):F.length≤p*hits (v x):=by
    obtain ⟨alive_,no⟩:=List.mem_filter.mp hx
    exact distance x (List.mem_filter.mp alive_).2 (fun h=>by simp [v,(satisfaction F x).mpr h] at no)
  have built_:=built F.get counter exact_ p A (3*n) pos
  have same:=all_models (cube n) v A pos vars (cube_length n).le d
  have rows_:(cube n).filter (zeroPred (compiled F.get (construct F.get counter p A (3*n)).systems))=
      (cube n).filter (model v):=by
    rw [built_.1,←same];apply List.filter_congr;intro x _;exact evaluates ..
  refine ⟨rows_,?_,built_.2⟩
  intro x
  have eq_:=Iff.of_eq (congrArg (fun xs=>x∈xs) rows_)
  simpa only [List.mem_filter,cube_all,true_and,v,satisfaction] using eq_

end Paper7.MainGreedy
#print axioms Paper7.MainGreedy.original
