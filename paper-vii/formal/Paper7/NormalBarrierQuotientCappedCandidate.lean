import Paper7.NormalBarrierQuotientOriginalRecovery
import Paper7.NormalBarrierQuotientBranch

/-! An unpromised circuit is handled by a total computation. The real
winning score supplies a short comparison with the requested rank. A
candidate exceeding the cap is replaced by the fixed rank-zero output. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Capped
open QuadraticVerifier TraceSlices BinaryModulus.Physical BinaryModulus.Physical.Voting
open SliceScore OriginalRecovery NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def bad (x : Hidden.Job) := decide (x.r < (result_ x).rank)
def candidate (x : Hidden.Job) := if bad x then constantOut x.w false else result_ x
def archive (x : Hidden.Job) := FromRank.ar x
def saved (x : Hidden.Job) := ChooseSlice.result_ (archive x)
def src (x : Hidden.Job) := FromRank.source_ x
def ctx (x : Hidden.Job) := Files.pair (saved x) (src x)
def tagged (x : Hidden.Job) := bad x::src x
def time (x : Hidden.Job) := (2^Hidden.K x)^2
def space (x : Hidden.Job) := 2^Hidden.K x
def file_ (x : Hidden.Job) := QuotientFile.encode (candidate x)
theorem positive (x : Hidden.Job) : 0<time x := by dsimp [time];positivity
theorem room (x : Hidden.Job) : 0<space x := Nat.two_pow_pos _

theorem rank_eq (x : Hidden.Job) : (result_ x).rank=rank (archive x) (ChooseSlice.winner (archive x)) := Gaussian.dimension_ _
theorem limited (x : Hidden.Job) : (candidate x).rank≤x.r := by
  unfold candidate bad;by_cases h:x.r<(result_ x).rank
  · simp [h,constantOut]
  · simpa [h] using (Nat.le_of_not_gt h)
theorem kept (x : Hidden.Job) (cap : dimension (Hidden.predicate x)≤x.r) : candidate x=result_ x := by
  have small:=(OriginalRecovery.correct x cap).1.le.trans cap
  simp [candidate,bad,Nat.not_lt.mpr small]

theorem measured : ScaledRounds.Runs src saved time space := by
  apply FromRank.with_archive
  obtain ⟨D,o,A,e,run_⟩:=ChooseSlice.work;refine ⟨D,o,A,e,?_⟩;intro x
  simpa only [saved,archive,FromRank.degree_eq,ChooseSlice.Q_,sq] using run_ (FromRank.ar x)

theorem mark : Prints ctx tagged := by
  let ar:=archive
  let bx:=fun x=>ChooseSlice.winner (ar x)
  let hdr:=fun x=>ChooseSlice.hdr (ar x)
  let b:=fun x=>mask (degree (ar x)) (bx x)
  let v:=fun x=>score (ar x) (bx x)
  let sub:=fun x=>Files.pair (b x) (v x)
  let r:=fun x : Hidden.Job=>tally x.r
  have out : Prints ctx (fun x=>Files.pair (hdr x) (sub x)) := (fst_ saved src).congr (fun x=>ChooseSlice.outputs _)
  have old:=snd_ saved src
  have field:=out.then_ (snd_ hdr sub)
  have dd:=(field.then_ (fst_ b v)).length_.congr (fun x=>congrArg tally (NativeDfsLeaf.MaskFile.size ..))
  have rr:=old.then_ (snd_ Hidden.code r)
  let dif:=fun x=>degree (ar x)-x.r
  have width : Prints ctx (fun x=>tally (dif x)) := ((dd.both rr).then_ (difference _ _)).congr
    (by intro x;simp [tally,dif,r])
  have twice : Prints ctx (fun x=>tally (2*dif x)) := (width.append width).congr (by intro x;simp only [tally,two_mul,List.replicate_add])
  let threshold:=fun x=>tally (2*dif x+1+1+1)
  have lim : Prints ctx threshold := twice.successor.successor.successor
  have test:=((field.then_ (snd_ b v)).both lim).then_ (lessThan v threshold)
  have flag : Prints ctx (fun x=>[bad x]) := test.congr (by
    intro x;apply congrArg List.singleton;apply Bool.eq_iff_iff.mpr
    simp only [bad,decide_eq_true_eq,v,threshold,tally,List.length_replicate,SliceScore.size,rank_eq,dif]
    have le:=rank_le (archive x) (ChooseSlice.winner (archive x))
    change 2*(degree (ar x)-rank (ar x) (bx x)+1)+1 < 2*(degree (ar x)-x.r)+1+1+1 ↔ x.r<rank (ar x) (bx x)
    change rank (ar x) (bx x)≤degree (ar x) at le;omega)
  exact flag.append old

theorem marking : ScaledRounds.Runs src tagged time space := by
  obtain ⟨A,e,bd⟩:=FromRank.arc_size
  have price : PolyBound (fun n=>12*(A*(n+1)^e+1)) := by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,k,bill⟩:=price
  apply ScaledRounds.around positive room (copy src) measured mark K k
  intro x;apply le_trans _ (bill (src x).length)
  have n:=bd x;change (ChooseSlice.hdr (archive x)).length≤A*((src x).length+1)^e at n
  have dk:=OriginalRecovery.k_le (archive x)
  have cap:=score_size (archive x) (ChooseSlice.winner (archive x))
  unfold saved;rw [ChooseSlice.outputs];simp only [NativeDfsLeaf.Product.pair_size,NativeDfsLeaf.MaskFile.size];omega

theorem named : ScaledRounds.Runs src file_ time space := by
  let L:={x : Hidden.Job // bad x=false}
  let R:={x : Hidden.Job // bad x=true}
  have orig : ScaledRounds.Runs tagged (fun x=>QuotientFile.encode (result_ x)) time space :=
    ScaledRounds.before_poly (dropOne bad src).computes OriginalRecovery.named positive room
  have zero : Computes tagged (fun x=>QuotientFile.encode (constantOut x.w false)) :=
    (constant tagged (Files.pair [] (Files.pair [] [false]))).computes.congr (fun x=>(QuotientFile.constant_file false x.w).symm)
  have fallback := ScaledRounds.larger (ScaledRounds.polynomial zero) positive room
  have left : ScaledRounds.Runs (tagged∘(Subtype.val:L→Hidden.Job)) (file_∘Subtype.val) (time∘Subtype.val) (space∘Subtype.val) := by
    obtain ⟨D,o,A,e,raw⟩:=orig;refine ⟨D,o,A,e,?_⟩;intro x
    simpa only [Function.comp_apply,file_,candidate,x.property,Bool.false_eq_true,if_false] using raw x.val
  have right : ScaledRounds.Runs (tagged∘(Subtype.val:R→Hidden.Job)) (file_∘Subtype.val) (time∘Subtype.val) (space∘Subtype.val) := by
    obtain ⟨D,o,A,e,raw⟩:=fallback;refine ⟨D,o,A,e,?_⟩;intro x
    simpa only [Function.comp_apply,file_,candidate,x.property,if_true] using raw x.val
  have run_:=ScaledRounds.partition tagged file_ bad time space positive room (takeBit bad src)
    (Subtype.val:L→Hidden.Job) (Subtype.val:R→Hidden.Job) left right
    (fun x=>by cases b:bad x with
               | false=>exact Or.inl ⟨⟨x,b⟩,rfl,rfl⟩
               | true=>exact Or.inr ⟨⟨x,b⟩,rfl,rfl⟩)
  exact ScaledRounds.compose marking run_ positive (fun _=>le_rfl) (fun _=>le_rfl) (fun _=>le_rfl) (fun _=>le_rfl) 1 1
    (by intro x;simp [tagged])

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Capped
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Capped.named
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Capped.kept

