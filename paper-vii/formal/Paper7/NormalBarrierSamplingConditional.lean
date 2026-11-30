import Paper7.NormalBarrierSamplingBudget

/-! Exact conditional distribution of the returned nonzero vectors.
The discarded tapes are counted in the original complete fair sample
space; conditional uniformity follows from equal actual tape fibers. -/
noncomputable section
namespace Paper7.NormalBarrier.Sampling
open scoped BigOperators Classical
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

abbrev Outcome (w : ℕ) := {z : Fin w→K // ∀i,z i≠0}
abbrev Good (w r : ℕ) := {x : Seed (K:=K) w r // ∀i,first (x i)≠none}
def result {w r : ℕ} (x : Good (K:=K) w r) : Outcome (K:=K) w :=
  ⟨fun i=>(first (x.val i)).getD 0,by
    intro i;cases h:first (x.val i) with
    | none=>exact False.elim (x.property i h)
    | some z=>simpa [h] using nonzero h⟩

omit [Fintype K] in
theorem result_spec {w r : ℕ} (x : Good (K:=K) w r) (i : Fin w) :
    first (x.val i)=some ((result x).val i) := by
  cases h:first (x.val i) with
  | none=>exact False.elim (x.property i h)
  | some z=>simp [result,h]

def pullback {w r : ℕ} (z : Outcome (K:=K) w) :
    {x : Good (K:=K) w r // result x=z}≃jointFiber (r:=r) z.val where
  toFun x:=⟨x.val.val,fun i=>(result_spec x.val i).trans (by rw [x.property])⟩
  invFun x:=⟨⟨x.val,fun i=>by rw [x.property i];exact Option.some_ne_none _⟩,by
    apply Subtype.ext;funext i
    change (first (x.val i)).getD 0=z.val i
    rw [x.property i];rfl⟩
  left_inv _:=rfl
  right_inv _:=rfl

def fiberSize (w r : ℕ) := Fintype.card (jointFiber (K:=K) (w:=w) (r:=r) (fun _=>1))

theorem fiber_size {w r : ℕ} (z : Outcome (K:=K) w) :
    Fintype.card {x : Good (K:=K) w r // result x=z}=fiberSize (K:=K) w r := by
  rw [Fintype.card_congr (pullback z)]
  exact independent_uniform z.val (fun _=>1) z.property (fun _=>one_ne_zero)

theorem uniform_sum {w r : ℕ} (f : Outcome (K:=K) w→ℕ) :
    (∑x : Good (K:=K) w r,f (result x))=fiberSize (K:=K) w r*∑z,f z := by
  rw [←Fintype.sum_fiberwise' result f,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro z _
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,fiber_size]

theorem uniform_card (w r : ℕ) :
    Fintype.card (Good (K:=K) w r)=fiberSize (K:=K) w r*Fintype.card (Outcome (K:=K) w) := by
  simpa using uniform_sum (w:=w) (r:=r) (fun _=>1)

def count {A : Type*} [Fintype A] (P : A→Bool) :=
  (Finset.univ.filter (fun a=>P a=true)).card

theorem uniform_count {w r : ℕ} (P : Outcome (K:=K) w→Bool) :
    count (fun x : Good (K:=K) w r=>P (result x))=fiberSize (K:=K) w r*count P := by
  simp only [count,Finset.card_filter]
  exact uniform_sum (fun z=>if P z=true then 1 else 0)

theorem accounted (w r : ℕ) :
    (failed (K:=K) w r).card+Fintype.card (Good (K:=K) w r)=Fintype.card (Seed (K:=K) w r) := by
  have part:=Finset.filter_card_add_filter_neg_card_eq_card (s:=(Finset.univ:Finset (Seed (K:=K) w r)))
    (fun x=>∃i,first (x i)=none)
  rw [Fintype.card_subtype]
  simpa only [failed,not_exists,Finset.card_univ] using part

def trial {w r : ℕ} (P : Outcome (K:=K) w→Bool) (x : Seed (K:=K) w r) : Bool :=
  if h:∀i,first (x i)≠none then P (result ⟨x,h⟩) else false

theorem trial_count {w r : ℕ} (P : Outcome (K:=K) w→Bool) :
    count (trial (r:=r) P)=count (fun x : Good (K:=K) w r=>P (result x)) := by
  unfold count
  symm
  apply Finset.card_bij (fun x _=>x.val)
  · intro x hx
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
    simpa only [trial,dif_pos x.property] using hx
  · intro a _ b _ equal;exact Subtype.ext equal
  · intro x hx
    have yes:trial P x=true:=(Finset.mem_filter.mp hx).2
    unfold trial at yes
    split at yes
    next good=>exact ⟨⟨x,good⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩,rfl⟩
    next bad=>exact False.elim (Bool.noConfusion yes)

theorem quarter (w : ℕ) (P : Outcome (K:=K) w→Bool)
    (half : Fintype.card (Outcome (K:=K) w)≤2*count P) :
    Fintype.card (Seed (K:=K) w (drawBudget w))≤4*count (trial (r:=drawBudget w) P) := by
  have q:2≤Fintype.card K:=Fintype.one_lt_card
  have lose:=bounded_failure w q
  have balance:=accounted (K:=K) w (drawBudget w)
  have good:=Nat.mul_le_mul_left (fiberSize (K:=K) w (drawBudget w)) half
  rw [←uniform_card,show fiberSize (K:=K) w (drawBudget w)*(2*count P)=
      2*(fiberSize (K:=K) w (drawBudget w)*count P) by ring,←uniform_count,←trial_count] at good
  omega

theorem three (w : ℕ) (P : Outcome (K:=K) w→Bool)
    (half : Fintype.card (Outcome (K:=K) w)≤2*count P) :
    let miss:=Finset.univ.filter (fun x : Seed (K:=K) w (drawBudget w)=>trial P x=false)
    2*(Fintype.piFinset (fun _ : Fin 3=>miss)).card<Fintype.card (Fin 3→Seed (K:=K) w (drawBudget w)) := by
  let A:=Seed (K:=K) w (drawBudget w)
  let hit:=Finset.univ.filter (fun x:A=>trial P x=true)
  let miss:=Finset.univ.filter (fun x:A=>trial P x=false)
  have part:miss.card+hit.card=Fintype.card A := by
    simpa only [miss,hit,Bool.not_eq_false,Finset.card_univ] using
      Finset.filter_card_add_filter_neg_card_eq_card (s:=(Finset.univ:Finset A)) (fun x=>trial P x=false)
  exact StatePath.three_trials miss hit part (quarter w P half)

end Paper7.NormalBarrier.Sampling
#print axioms Paper7.NormalBarrier.Sampling.uniform_count
#print axioms Paper7.NormalBarrier.Sampling.three
