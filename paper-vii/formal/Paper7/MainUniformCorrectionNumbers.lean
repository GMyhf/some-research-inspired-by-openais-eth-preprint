import Paper7.MainUniformTaylorInputs
import Paper7.MainVisitBound

/-! Binary counts of all admissible touched/deleted prefixes. A
positive-order bin receives two choices at each selected variable.
The counts are computed with ordinary word arithmetic, without
materializing a unary counter of exponential length. -/
noncomputable section
namespace Paper7.MainUniform.Corrections
open NativeDfsControl NativeDfsControl.Files Numbers Polynomial
open scoped Polynomial BigOperators

def weight (n j:ℕ):ℕ:=n.choose j*2^j
def total (n q:ℕ):ℕ:=∑j∈Finset.range (q+1),weight n j
theorem zero (n:ℕ):total n 0=1:=by simp [total,weight]
theorem inc (n q:ℕ):total n (q+1)=total n q+weight n (q+1):=Finset.sum_range_succ ..
theorem pascal (n j:ℕ):weight (n+1) (j+1)=weight n (j+1)+2*weight n j:=by
  simp only [weight,Nat.choose_succ_succ,pow_succ];ring
theorem branch (n q:ℕ):total (n+1) (q+1)=total n (q+1)+2*total n q:=by
  induction q with
  | zero=>
    have a:=inc (n+1) 0;have b:=inc n 0;have c:=pascal n 0
    simp only [zero] at a b ⊢
    have w:weight n 0=1:=by simp [weight]
    omega
  | succ q ih=>
    have a:=inc (n+1) (q+1);have b:=inc n (q+1);have c:=inc n q;have d:=pascal n (q+1)
    omega
theorem empty (q:ℕ):total 0 q=1:=by
  induction q with
  | zero=>exact zero _
  | succ q ih=>rw [inc,ih];simp [weight]
theorem original_count (n q:ℕ):MainVisits.corrections n q=total n q:=by
  change (∑j∈Finset.range (min n q+1),weight n j)=_
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right n q)))
  intro j h ex
  have bound:=Finset.mem_range.mp h
  have lower:¬j<min n q+1:=fun lt_=>ex (Finset.mem_range.mpr lt_)
  have large:n<j:=by omega
  simp [weight,Nat.choose_eq_zero_of_lt large]
theorem bounded (n q:ℕ):total n q≤3^n:=by
  rw [←original_count]
  calc
    _ ≤ ∑j∈Finset.range (n+1),n.choose j*2^j:=Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left n q)))
    _ = 3^n:=by
      have h:=add_pow (2:ℕ) 1 n
      simpa only [one_pow,mul_one,one_mul,show (2:ℕ)+1=3 from rfl,Nat.cast_id,mul_comm] using h.symm

theorem min_ {α:Type} {s:α→Word} {a b:α→ℕ} (x:N s a) (y:N s b):N s (fun i=>min (a i) (b i)):=by
  apply (chooseN (lt_ x y) x y).congr;intro i;dsimp only;simp only [decide_eq_true_eq]
  by_cases h:a i<b i
  · simp only [if_pos h,min_eq_left h.le]
  · simp only [if_neg h,min_eq_right (le_of_not_gt h)]

def B (i:ℕ):ℤ:=if i=0 then 0 else 2
theorem factors (n:ℕ):(∏h:Fin (n+1),(C (1:ℤ)+C (B h.val)*X))=(1+C (2:ℤ)*X)^n:=by
  rw [Fin.prod_univ_succ];simp [B]
theorem binomial (n j:ℕ):((1+C (2:ℤ)*X)^n).coeff j=(weight n j:ℤ):=by
  have h:((1+X:ℤ[X])^n).comp (C 2*X)=(1+C (2:ℤ)*X)^n:=by simp
  rw [←h,comp_C_mul_X_coeff,coeff_one_add_X_pow]
  simp [weight]

theorem bin {α:Type} (s:α→Word) (w n j:α→ℕ) (positive:∀x,0<w x) (room:∀x,2<2^w x)
    (width:N s w) (size_:N s n) (at_:N s j):Words.Out s w (fun x=>(weight (n x) (j x):ℤ)):=by
  let f:=fun (_:α) (_:ℕ)=>(1:ℤ)
  let src:=fun z:Σx,Fin (n x+1)=>pair (s z.1) (tally z.2.val)
  have ix:N src (fun z=>z.2.val):=(copy src).computes.second
  have wr:N src (w∘Sigma.fst):=(copy src).computes.first.then_ (width.reindex Sigma.fst)
  have f0:=Words.nat_word src (w∘Sigma.fst) (fun _=>0) (fun _=>Nat.two_pow_pos _) wr (const src 0)
  have f1:=Words.nat_word src (w∘Sigma.fst) (fun _=>1) (fun z=>(by decide:1<2).trans (room z.1)) wr (const src 1)
  have f2:=Words.nat_word src (w∘Sigma.fst) (fun _=>2) (fun z=>room z.1) wr (const src 2)
  have g:Words.Out src (w∘Sigma.fst) (fun z=>B z.2.val):=by
    apply (Loops.choose (equals ix (const src 0)) f0 f2).congr;intro z
    dsimp only [B];simp only [decide_eq_true_eq];split_ifs <;>rfl
  let ix_:=fun x=>(⟨j x,Nat.lt_succ_self _⟩:Fin (j x+1))
  have p:=Taylor.coefficient s w (fun x=>n x+1) (fun x=>j x+1) ix_ (fun x i=>f x i.val) (fun _ i=>B i.val)
    positive (fun _=>Nat.succ_pos _) (fun _=>Nat.succ_pos _) width (plus size_ (const s 1)) (plus at_ (const s 1)) at_ f1 g
  apply p.congr;intro x;dsimp only [f,ix_];rw [factors,binomial]

theorem count {α:Type} (s:α→Word) (w n q:α→ℕ) (positive:∀x,0<w x) (room:∀x,2<2^w x)
    (width:N s w) (size_:N s n) (limit:N s q):Words.Out s w (fun x=>(total (n x) (q x):ℤ)):=by
  let hi:=fun x=>min (n x) (q x)+1
  let src:=fun z:Σx,Fin (hi x)=>pair (s z.1) (tally z.2.val)
  have old:Computes src (s∘Sigma.fst):=(copy src).computes.first
  have work:=bin src (w∘Sigma.fst) (n∘Sigma.fst) (fun z=>z.2.val) (fun z=>positive z.1) (fun z=>room z.1)
    (old.then_ (width.reindex Sigma.fst)) (old.then_ (size_.reindex Sigma.fst)) (copy src).computes.second
  have sum:=Words.Fold.apply_ s w hi (fun x j=>(weight (n x) j.val:ℤ)) false positive (fun _=>Nat.succ_pos _)
    width (plus (min_ size_ limit) (const s 1)) work
  apply sum.congr;intro x;dsimp only;simp only [Bool.false_eq_true,if_false,←Nat.cast_sum]
  rw [Fin.sum_univ_eq_sum_range (weight (n x)) (hi x)]
  exact congrArg (fun k:ℕ=>NativeBinary.encode (w x) ((k:ℤ):FinitePrecision.Word (w x))) (original_count (n x) (q x))

end Paper7.MainUniform.Corrections
#print axioms Paper7.MainUniform.Corrections.branch
#print axioms Paper7.MainUniform.Corrections.count
