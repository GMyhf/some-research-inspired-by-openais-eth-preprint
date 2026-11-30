import PhysicalGreedyLoop
import PhysicalGreedyCompare

namespace ETHSharpOuter.PhysicalGreedy
open Paper7
open Paper7.NativeDfsControl.Files
open Paper7.NativeDfsLeaf.MaskFile (mask size)
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

structure Live where
  rankWidth : ℕ
  countWidth : ℕ
  rank : ℕ
  bound : ℕ
  bestRank : ℕ
  bestCount : ℕ
  currentCount : ℕ
  body : Word
  rank_live : rank < bound
  bound_fit : bound < 2^rankWidth
  best_rank_fit : bestRank < 2^rankWidth
  best_fit : bestCount < 2^countWidth
  count_fit : currentCount < 2^countWidth

def Live.bank (s : Live) : Bank :=
  ⟨mask s.rankWidth s.rank,mask s.rankWidth s.bestRank,mask s.countWidth s.bestCount,
    pair (mask s.rankWidth s.bound) s.body⟩

def Live.response (s : Live) : Word := mask s.countWidth s.currentCount

def Live.nextBank (s : Live) : Bank :=
  ⟨mask s.rankWidth (s.rank+1),
    mask s.rankWidth (if s.currentCount<s.bestCount then s.rank else s.bestRank),
    mask s.countWidth (min s.currentCount s.bestCount),
    s.bank.context⟩

def Live.stopped (s : Live) : Bool := !(decide (s.rank+1<s.bound))

def Live.paired (s : Live) : Word := pair s.response (false::s.bank.encode)

theorem live_post :
    Prints Live.paired (fun s : Live => s.stopped::s.nextBank.encode) := by
  let src := Live.paired
  have x : Prints src Live.response := fst_ _ _
  have old : Prints src (fun s : Live => false::s.bank.encode) := snd_ _ _
  have raw : Prints src (fun s : Live => s.bank.encode) :=
    old.then_ (dropOne (fun _=>false) (fun s : Live=>s.bank.encode))
  have raw' : Prints src
    (fun s : Live => pair (mask s.rankWidth s.rank)
      (pair (mask s.rankWidth s.bestRank)
        (pair (mask s.countWidth s.bestCount) (pair (mask s.rankWidth s.bound) s.body)))) := raw
  have r := raw'.first
  have best := raw'.second.first
  have count := raw'.second.second.first
  have ctx := raw'.second.second.second
  have cap := ctx.first
  let cur : Live→Paper7.NativeDfsLeaf.MaskFile.Cursor := fun s =>
    ⟨s.rankWidth,s.rank,s.rank_live.trans s.bound_fit⟩
  have adv := r.then_ (Paper7.NativeDfsLeaf.MaskFile.advanced.reindex cur)
  have nxt : Prints src (fun s : Live => mask s.rankWidth (s.rank+1)) :=
    adv.then_ (dropOne (fun s : Live => decide (s.rank+1=2^s.rankWidth))
      (fun s => mask s.rankWidth (s.rank+1)))
  let compare : Live→CompareInput := fun s => ⟨s.countWidth,s.currentCount,s.bestCount,s.count_fit,s.best_fit⟩
  have improved : Prints src (fun s : Live => [decide (s.currentCount<s.bestCount)]) :=
    (x.both count).then_ (binary_less.reindex compare)
  let compareStop : Live→CompareInput := fun s => ⟨s.rankWidth,s.rank+1,s.bound,
    (Nat.succ_le_of_lt s.rank_live).trans_lt s.bound_fit,s.bound_fit⟩
  have runMore : Prints src (fun s : Live => [decide (s.rank+1<s.bound)]) :=
    (nxt.both cap).then_ (binary_less.reindex compareStop)
  have done_ : Prints src (fun s : Live => [s.stopped]) :=
    (runMore.then_ (substitute (fun s : Live => [decide (s.rank+1<s.bound)]) (fun b=>[!b]))).congr
      (fun _=>rfl)
  have rbest : Prints src (fun s : Live => s.nextBank.incumbentRank) := by
    apply (Paper7.NativeDfsLeaf.MaskFile.choose improved r best).congr
    intro s
    by_cases h:s.currentCount<s.bestCount <;> simp [Live.nextBank,h]
  have cbest : Prints src (fun s : Live => s.nextBank.incumbentCount) := by
    apply (Paper7.NativeDfsLeaf.MaskFile.choose improved x count).congr
    intro s
    by_cases h:s.currentCount<s.bestCount
    · simp [Live.nextBank,Live.response,h,min_eq_left h.le]
    · simp [Live.nextBank,h,min_eq_right (Nat.le_of_not_gt h)]
  exact done_.append (nxt.both (rbest.both (cbest.both ctx)))

/-- The rank increment, stopper, tie-stable incumbent update and evaluator execute
on the same ordinary run. Only the score evaluator is supplied by the caller. -/
theorem physical_step (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e : ℕ, ∀ s : Live, ∀ t W,
      Paper7.NativeDfsControl.FileCall.Returns D d (Fields.word s.bank.request) (Fields.word s.response) t W →
      let P := C*((false::s.bank.encode).length+s.response.length+1)^e
      ∃ u ≤ P+t, Paper7.NativeDfsControl.FileCall.Returns Z o (Fields.word (false::s.bank.encode))
        (Fields.word (s.stopped::s.nextBank.encode)) u (P+W) := by
  exact callback (request_printer.reindex Live.bank) live_post D d

#print axioms live_post
#print axioms physical_step
end ETHSharpOuter.PhysicalGreedy


