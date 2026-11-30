import Paper7.MainConditional

/-! The label chooser charges one visit for each evaluation of a local
conditional table. Its outer key and candidate loops are explicit. -/

namespace Paper7.MainConditional
open scoped BigOperators
open MainAverage

variable {J K H X A B:Type} [DecidableEq J] [Fintype K] [DecidableEq K] [Fintype H]

private theorem fst_sum [AddCommMonoid A] [AddCommMonoid B] (u:Finset X) (f:X→A×B) :
    (∑i∈u,f i).1=∑i∈u,(f i).1 := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u fresh ih => simp [fresh,ih]

private theorem snd_sum [AddCommMonoid A] [AddCommMonoid B] (u:Finset X) (f:X→A×B) :
    (∑i∈u,f i).2=∑i∈u,(f i).2 := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u fresh ih => simp [fresh,ih]

noncomputable def Term.sweep (z:Term J K) (p:State J K) : ℚ×ℕ :=
  let sums := ∑ a:z.scope→K,(z.eval (overlay p z.scope a),(1:ℕ))
  (sums.1/Fintype.card (z.scope→K),sums.2)

omit [DecidableEq K] in
theorem Term.sweep_value (z:Term J K) (p:State J K) : (z.sweep p).1=z.conditional p := by
  simp [Term.sweep,fst_sum,Term.conditional,mean]

omit [DecidableEq K] in
theorem Term.sweep_visits (z:Term J K) (p:State J K) :
    (z.sweep p).2=(Fintype.card K)^z.scope.card := by simp [Term.sweep,snd_sum]

noncomputable def tables (z:H→Term J K) (p:State J K) : ℚ×ℕ := ∑ e,(z e).sweep p

noncomputable def visits (z:H→Term J K) : ℕ := ∑e, (Fintype.card K)^(z e).scope.card

omit [DecidableEq K] in
theorem tables_eq (z:H→Term J K) (p:State J K) :
    tables z p=(cost z p,visits z) := Prod.ext
      (by simp [tables,fst_sum,Term.sweep_value,cost])
      (by simp [tables,snd_sum,Term.sweep_visits,visits])

def leastCount (s:K→ℚ×ℕ) (d:K) : List K→K×ℕ
  | [] => (d,0)
  | k::ks =>
    let prev := leastCount s d ks
    let left := s k
    let right := s prev.1
    (if left.1≤right.1 then k else prev.1,prev.2+left.2+right.2)

omit [Fintype K] [DecidableEq K] in
theorem leastCount_eq (s:K→ℚ) (charge:ℕ) (d:K) (ks:List K) :
    leastCount (fun k => (s k,charge)) d ks=(least s d ks,2*ks.length*charge) := by
  induction ks with
  | nil => simp [leastCount,least]
  | cons k ks ih => simp [leastCount,least,ih]; ring

noncomputable def completeCount (terms:H→Term J K) (pool:List K) (d:K) :
    List J→State J K→(State J K)×ℕ
  | [],p => (p,0)
  | j::js,p =>
    if p j=none then
      let selected := leastCount (fun k => tables terms (Function.update p j (some k))) d pool
      let next := completeCount terms pool d js (Function.update p j (some selected.1))
      (next.1,selected.2+next.2)
    else completeCount terms pool d js p

theorem completeCount_bound (terms:H→Term J K) (pool:List K) (d:K) (js:List J) (p:State J K) :
    (completeCount terms pool d js p).1=complete pool d (cost terms) js p ∧
    (completeCount terms pool d js p).2≤js.length*(2*pool.length*visits terms) := by
  induction js generalizing p with
  | nil => simp [completeCount,complete]
  | cons j js ih =>
    simp only [completeCount,complete]
    split
    next free =>
      simp only [tables_eq,leastCount_eq,List.length_cons,Nat.succ_mul]
      obtain ⟨value,bound⟩ := ih (Function.update p j (some (least (fun k => cost terms (Function.update p j (some k))) d pool)))
      exact ⟨value,(Nat.add_le_add_left bound _).trans_eq (by ring)⟩
    next used =>
      have h := ih p
      exact ⟨h.1,h.2.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩

omit [DecidableEq J] [DecidableEq K] in
theorem visits_bound (terms:H→Term J K) (arity:ℕ) (small:∀e,(terms e).scope.card≤arity) [Nonempty K] :
    visits terms≤Fintype.card H*(Fintype.card K)^arity := by
  simpa [visits] using Finset.sum_le_sum (s := Finset.univ) (fun (e:H) _ =>
    Nat.pow_le_pow_right (Fintype.card_pos (α := K)) (small e))

noncomputable def produce (terms:H→Term J K) (pool:List K) (d:K) (js:List J) (j:J) : K :=
  ((completeCount terms pool d js (fun _ => none)).1 j).getD d

theorem produce_le [Fintype J] [Inhabited K] (terms:H→Term J K) (pool:List K) (full:∀k,k∈pool) (d:K)
    (js:List J) (covered:∀j,j∈js) :
    (∑e,(terms e).eval (fun j => produce terms pool d js j.val))≤
    mean (fun a:J→K => ∑e,(terms e).eval (fun j => a j.val)) := by
  let init : State J K := fun _ => none
  let last := complete pool d (cost terms) js init
  let result := produce terms pool d js
  have fixed (j:J) : last j=some (result j) := by
    obtain ⟨k,hit⟩ := complete_fills pool d (cost terms) js init j (covered j)
    change last j=some ((completeCount terms pool d js init).1 j |>.getD d)
    rw [(completeCount_bound ..).1,hit]
    exact hit
  have done : cost terms last=∑e,(terms e).eval (fun j => result j.val) := by
    unfold cost
    have eq := funext fixed
    rw [eq]
    exact Finset.sum_congr rfl (fun e _ => (terms e).complete result)
  have start : cost terms init=mean (fun a:J→K => ∑e,(terms e).eval (fun j => a j.val)) := by
    rw [mean_sum]
    exact Finset.sum_congr rfl (fun e _ => (terms e).initial)
  calc
    _ = cost terms last := done.symm
    _ ≤ cost terms init := complete_le terms pool full d js init
    _ = _ := start

end Paper7.MainConditional

#print axioms Paper7.MainConditional.completeCount_bound
#print axioms Paper7.MainConditional.produce_le
