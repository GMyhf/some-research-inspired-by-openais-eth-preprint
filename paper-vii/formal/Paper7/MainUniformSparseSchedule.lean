import Paper7.MainUniformSparseLogic
import Paper7.MainUniformMinimum

/-! Integer scheduling from the declared n. The machine searches the
entire ceiling-log interval, computes the maximizing dyadic exponent and
the actual threshold and terminal occurrence bound on its work tapes. -/
noncomputable section
namespace Paper7.MainUniform.SparseSchedule
open MainSparse SparseLogic NativeDfsControl NativeDfsControl.Files Numbers SumDispatch
open scoped BigOperators
variable {α:Type} {s:α→Word} {n:α→ℕ}
def accepted (P:ℕ→Prop) [DecidablePred P] (v:ℕ):ℕ:=if P v then v else 0
def score (P:ℕ→Prop) [DecidablePred P] (b:ℕ) (i:Fin (b+1)):ℕ:=b-accepted P i.val
theorem greatest_value (P:ℕ→Prop) [DecidablePred P] (b:ℕ):
    accepted P (Minimum.chosen (Nat.succ_pos b) (score P b)).val=Nat.findGreatest P b:=by
  let a:=Minimum.chosen (Nat.succ_pos b) (score P b)
  have le_ (i:Fin (b+1)):accepted P i.val ≤ i.val:=by unfold accepted;split <;>omega
  have best (j:Fin (b+1)):accepted P j.val≤accepted P a.val:=by
    have h:score P b a≤score P b j:=Minimum.best _ _ _
    unfold score at h;have aj:=le_ a;have jj:=le_ j;have x:=a.isLt;have y:=j.isLt;omega
  symm;apply Nat.findGreatest_eq_iff.mpr
  refine ⟨(le_ a).trans (Nat.le_of_lt_succ a.isLt),?_,?_⟩
  · unfold accepted;split <;>simp_all
  · intro j h bound valid
    have g:=best ⟨j,Nat.lt_succ_of_le bound⟩
    have e:accepted P j=j:=if_pos valid;exact (Nat.not_le_of_lt h) (by change accepted P j≤_ at g;rw [e] at g;exact g)

theorem greatest {B:α→ℕ} (sz:N s B) (P:(x:α)→ℕ→Prop) [∀x,DecidablePred (P x)]
    (flag:Test (key s (n:=fun x=>B x+1)) (fun z=>P z.1 z.2.val)):N s (fun x=>Nat.findGreatest (P x) (B x)):=by
  let T:=fun x=>B x+1;let row:=key s (n:=T);let g:=fun x=>score (P x) (B x)
  let a:=fun x=>Minimum.chosen (Nat.succ_pos (B x)) (g x)
  have value_:N row (fun z=>accepted (P z.1) z.2.val):=by
    apply (SparseLogic.choose flag (ordinal s T) (const row 0)).congr;intro x;by_cases h:P x.1 x.2.val <;>simp [accepted,h]
  have item:N row (fun z=>g z.1 z.2):=minus (earlierN sz) value_
  have win:N s (fun x=>(a x).val):=Minimum.computed s T g (fun _=>Nat.succ_pos _) (plus sz (const s 1)) item
  let f:=fun x=>(⟨x,a x⟩:Item T)
  have ctx:Computes s (row∘f):=(copy s).computes.both win
  exact (ctx.then_ (value_.reindex f)).congr (fun x=>congrArg tally (greatest_value (P x) (B x)))
theorem ceiling (m:ℕ) (pos:0<m):2^Nat.clog 2 m≤2*m:=by
  cases e:Nat.clog 2 m with
  | zero=>simp;omega
  | succ v=>
    have gt:1<m:=by
      by_contra! h
      have eq_:m=1:=by omega
      simp [eq_] at e
    have low:=Nat.pow_pred_clog_lt_self (by decide:1<2) gt
    rw [e] at low;simp only [Nat.pred_succ] at low;rw [pow_succ];omega
theorem outer (k:ℕ) (nv:N s n) (np:∀x,0<n x) (lp:∀x,0<Nat.clog 2 (n x)):
    N s (fun x=>outerParameter k (n x)):=by
  let L:=fun x=>Nat.clog 2 (n x);let ν:=fun x=>Nat.clog 2 (L x);let T:=fun x=>L x+1
  let row:=key s (n:=T)
  have log:N s L:=Schedule.log_ s n np nv
  have v:N s ν:=Schedule.log_ s L lp log
  have tw:=TupleWords.Grid.power row (fun _=>2) (fun z=>z.2.val) (fun z=>2*n z.1) (fun _=>Nat.zero_lt_two)
    (fun z=>(Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_lt_succ z.2.isLt)).trans (ceiling (n z.1) (np z.1)))
    (const row 2) (ordinal s T) (mul (const row 2) (earlierN nv))
  have price:=timesPower 2 (mul (timesPower k tw) (timesPower (k+1) (earlierN (n:=T) v)))
  exact greatest log (fun x t=>tradeoff k (ν x) t≤L x) (le_ price (earlierN log))
theorem parameters (k:ℕ) (nv:N s n) (np:∀x,0<n x) (lp:∀x,0<Nat.clog 2 (n x)):
    N s (fun x=>parameter k (outerParameter k (n x))) ∧ N s (fun x=>leafOccurrence k (outerParameter k (n x))) ∧
    N s (fun x=>depthConstant k (parameter k (outerParameter k (n x)))*n x):=by
  let T:=fun x=>outerParameter k (n x)
  have t:=outer k nv np lp
  have tw:=TupleWords.Grid.power s (fun _=>2) T (fun x=>2*n x) (fun _=>Nat.zero_lt_two)
    (fun x=>(Nat.pow_le_pow_right Nat.zero_lt_two (Nat.findGreatest_le _)).trans (ceiling _ (np x))) (const s 2) t (mul (const s 2) nv)
  have lo:=Schedule.log_ s (fun x=>T x+1) (fun _=>Nat.succ_pos _) (plus t (const s 1))
  have next:=TupleWords.Grid.power s (fun _=>2) (fun x=>Nat.clog 2 (T x+1)) (fun x=>2*(T x+1)) (fun _=>Nat.zero_lt_two)
    (fun x=>ceiling _ (Nat.succ_pos _)) (const s 2) lo (mul (const s 2) (plus t (const s 1)))
  have mu:N s (fun x=>parameter k (T x)):=by
    apply (mul (mul tw next) (const s (2^safetyExponent k))).congr;intro x;dsimp only [parameter,sizeExponent];rw [pow_add,pow_add]
  have sum_ (d:ℕ):N s (fun x=>∑i∈Finset.range d,(3*parameter k (T x))^i):=by
    induction d with
    | zero=>simpa only [Finset.range_zero,Finset.sum_empty] using const s 0
    | succ d ih=>simpa only [Finset.sum_range_succ] using plus ih (timesPower d (mul (const s 3) mu))
  exact ⟨mu,mul (const s 4) (timesPower (k-1) mu),mul (mul (const s 4) (sum_ (k-1))) nv⟩
end Paper7.MainUniform.SparseSchedule
#print axioms Paper7.MainUniform.SparseSchedule.parameters
