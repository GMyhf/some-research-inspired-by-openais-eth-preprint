import Paper7.NormalBarrierQuotientWinningSlice
import Paper7.NormalBarrierQuotientScaledRounds
import Paper7.NativeDfsComparedFields

/-! A short-record ordinary worker builds its trace-slice request from the
live circuit header and field counter, compares the two physical score
lengths, preserves the winning index, and signals the final counter step. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.ChooseSlice
open BinaryModulus BinaryModulus.Physical BinaryModulus.Physical.Voting SliceScore
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical

def hdr (a : Archive) := Voting.header a.p
def record_ (a : Archive) (j : ℕ) := Files.pair (mask (degree a) (best a j).index) (best a j).data
def physical (a : Archive) (j : ℕ) := Files.pair (hdr a) (Files.pair (mask (degree a) j) (record_ a j))
abbrev Job_ := Σa : Archive,Fin (Q_ a)
def body (x : Job_) := TraceClock.from_ Q_ physical x
def ending (x : Job_) := TraceClock.into Q_ physical x
def address (x : Job_) := mask (degree x.1) x.2.val
def previous (x : Job_) := record_ x.1 x.2.val
def answer_ (x : Job_) := SliceScore.score x.1 x.2.val
def context (x : Job_) := Files.pair (answer_ x) (body x)
def request_ (x : Job_) := SliceScore.src x.1 x.2.val

theorem fields : Prints body (fun x=>hdr x.1) ∧ Prints body address ∧ Prints body previous := by
  let h := fun x : Job_ => hdr x.1
  let s := fun x : Job_ => Files.pair (address x) (previous x)
  have skip := dropOne (fun _ : Job_=>false) (fun x=>physical x.1 x.2.val)
  have tail_ := skip.then_ (snd_ h s)
  exact ⟨skip.then_ (fst_ h s),tail_.then_ (fst_ address previous),tail_.then_ (snd_ address previous)⟩

theorem make_request : Prints body request_ := by
  let c := fun x : Job_ => ExplicitFile.word x.1.p.C
  let w := fun x : Job_ => tally x.1.p.w
  let m := fun x : Job_ => RawTape.bits x.1.p.m
  let detail := fun x : Job_ => Files.pair (w x) (m x)
  have rest := fields.1.then_ (snd_ c detail)
  have parm : Prints body (fun x=>RawTape.bits (ModulusScan.digits (degree x.1) x.2.val)) :=
    fields.2.1.congr (fun x=>(ModulusScan.Search.packed_bits ..).symm)
  exact (fields.1.then_ (fst_ c detail)).both ((rest.then_ (fst_ w m)).both ((rest.then_ (snd_ w m)).both parm))

theorem update : Prints context ending := by
  let mask_ := fun x : Job_ => mask (degree x.1) (best x.1 x.2.val).index
  let data_ := fun x : Job_ => (best x.1 x.2.val).data
  let better := fun x : Job_ => decide ((answer_ x).length<(data_ x).length)
  let fresh := fun x : Job_ => Files.pair (address x) (answer_ x)
  have old := snd_ answer_ body
  have new_ := fst_ answer_ body
  have cur := old.then_ fields.2.1
  have prior := old.then_ fields.2.2
  have prevData := prior.then_ (snd_ mask_ data_)
  have flag : Prints context (fun x=>[better x]) := (new_.both prevData).then_ (lessThan answer_ data_)
  have next : Prints context (fun x=>record_ x.1 (x.2.val+1)) :=
    (NativeDfsLeaf.MaskFile.choose flag (cur.both new_) prior).congr (fun x => by
      change (if better x then fresh x else previous x)=_
      by_cases cmp : (SliceScore.score x.1 x.2.val).length<(best x.1 x.2.val).data.length <;>
        simp [better,answer_,data_,fresh,record_,best,cmp,previous,address])
  let over := fun x : Job_ => decide (x.2.val+1=Q_ x.1)
  let adv := fun x : Job_ => mask (degree x.1) (x.2.val+1)
  have moving : Prints context (fun x=>over x::adv x) := cur.then_
    (advanced.reindex (fun x : Job_ => (⟨degree x.1,x.2.val,x.2.isLt⟩:Cursor)))
  exact (moving.then_ (takeBit over adv)).append ((old.then_ fields.1).both ((moving.then_ (dropOne over adv)).both next))

theorem worker : ScaledRounds.Runs body ending (fun x=>Q_ x.1) (fun x=>Q_ x.1) := by
  obtain ⟨D,o,A,e,solve⟩ := SliceScore.named
  have inner : ScaledRounds.Runs request_ answer_ (fun x=>Q_ x.1) (fun x=>Q_ x.1) :=
    ⟨D,o,A,e,fun x=>solve x.1 x.2.val⟩
  apply ScaledRounds.around (fun x=>Nat.two_pow_pos _) (fun x=>Nat.two_pow_pos _) make_request inner update 5 1
  intro x
  have cap : degree x.1≤(hdr x.1).length := k_room x.1.p
  have data := score_size x.1 x.2.val
  change (SliceScore.score x.1 x.2.val).length≤5*((false::physical x.1 x.2.val).length+1)^1
  simp only [physical,List.length_cons,pow_one,NativeDfsLeaf.Product.pair_size];omega

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.ChooseSlice

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.ChooseSlice.worker
