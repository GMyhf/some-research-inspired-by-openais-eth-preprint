import Paper7.NativeFamilyCompose

/-! A finite public pair is selected by its original rectangular
integer code. Invalid candidates produce no rows; the unique legal
candidate executes its complete original program exactly once. -/
namespace Paper7.NativePublicChoice
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

theorem all_empty {α β:Type} (xs:List α) (f:α→List β) (empty:∀x,x∈xs → f x=[]):xs.flatMap f=[]:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    rw [List.flatMap_cons,empty x (by simp),List.nil_append]
    exact ih (fun y hy=>empty y (by simp only [List.mem_cons];exact Or.inr hy))

theorem selected {α:Type} (N i:ℕ) (inside:i<N) (f:ℕ→List α):
    (List.range N).flatMap (fun j=>if j=i then f j else [])=f i:=by
  induction N with
  | zero=>omega
  | succ N ih=>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    by_cases last:i=N
    · subst i
      rw [if_pos rfl]
      have none:(List.range N).flatMap (fun j=>if j=N then f j else [])=[]:=by
        apply all_empty
        intro j hj
        exact if_neg (by have:=List.mem_range.mp hj;omega)
      rw [none,List.nil_append]
    · have smaller:i<N:=by omega
      rw [ih smaller,if_neg (Ne.symm last),List.append_nil]

def code (K tile mode:ℕ):ℕ:=1+tile*K+mode

theorem injective (K u v i j:ℕ) (hi:i<K) (hj:j<K) (same:code K u i=code K v j):u=v ∧ i=j:=by
  unfold code at same
  have uv:u=v:=by
    by_contra ne
    rcases lt_or_gt_of_ne ne with less|greater
    · have bound:=Nat.mul_le_mul_right K (show u+1≤v by omega)
      rw [Nat.add_mul,Nat.one_mul] at bound
      omega
    · have bound:=Nat.mul_le_mul_right K (show v+1≤u by omega)
      rw [Nat.add_mul,Nat.one_mul] at bound
      omega
  subst v
  exact ⟨rfl,by omega⟩

theorem selected_pair {α:Type} (R K u i:ℕ) (hu:u<R) (hi:i<K) (f:ℕ→ℕ→List α):
    (List.range R).flatMap (fun v=>(List.range K).flatMap
      (fun j=>if code K v j=code K u i then f v j else []))=f u i:=by
  have body:(fun v=>(List.range K).flatMap (fun j=>if code K v j=code K u i then f v j else []))=
      (fun v=>if v=u then f v i else []):=by
    funext v
    by_cases same:v=u
    · subst v
      rw [if_pos rfl]
      have select:(fun j=>if code K u j=code K u i then f u j else [])=
          (fun j=>if j=i then f u j else []):=by
        funext j
        have eq:(code K u j=code K u i)↔j=i:=by unfold code;omega
        simp only [eq]
      rw [select]
      exact selected K i hi (f u)
    · rw [if_neg same]
      apply all_empty
      intro j hj
      exact if_neg (fun h=>same (injective K v u j i (List.mem_range.mp hj) hi h).1)
  rw [body]
  exact selected R u hu (fun v=>f v i)

def pairCode (K:Term k):Term (k+2):=
  ((Term.constant 1).plus ((Term.var (Fin.last k).castSucc).times K.up.up)).plus (.var (Fin.last (k+1)))
def choose (R K candidate:Term k) (constant:Family k) (mode:Family (k+2)):Family k:=
  .branch candidate (.constant 0) constant
    (.each R (.each K.up (.branch (pairCode K) candidate.up.up mode .empty)))

theorem pair_code (K:Term k) (v:Fin k→ℕ) (u i:ℕ):
    (pairCode K).eval (extend (extend v u) i)=code (K.eval v) u i:=by
  simp only [pairCode,Term.plus,Term.times_value,Term.eval,Bin.eval,Term.lifted,
    extend,Fin.lastCases_castSucc,Fin.lastCases_last,code]

theorem zero (R K candidate:Term k) (constant:Family k) (mode:Family (k+2)) (v:Fin k→ℕ)
    (at0:candidate.eval v=0):(choose R K candidate constant mode).rows v=constant.rows v:=by
  simp only [choose,Family.rows,Term.eval,at0,if_true]

theorem pair (R K candidate:Term k) (constant:Family k) (mode:Family (k+2)) (v:Fin k→ℕ)
    (u i:ℕ) (hu:u<R.eval v) (hi:i<K.eval v) (at_:candidate.eval v=code (K.eval v) u i):
    (choose R K candidate constant mode).rows v=mode.rows (extend (extend v u) i):=by
  simp only [choose,Family.rows,Term.eval,Term.lifted,pair_code,at_]
  rw [if_neg (by unfold code;omega)]
  exact selected_pair _ _ u i hu hi (fun r j=>mode.rows (extend (extend v r) j))

#print axioms selected_pair
#print axioms pair
end Paper7.NativePublicChoice
