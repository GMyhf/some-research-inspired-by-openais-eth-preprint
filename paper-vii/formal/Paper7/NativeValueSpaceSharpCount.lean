import Paper7.NativeValueSpaceCountMachine

/-! An ordinary #P function and its complete raw bit-oracle grammar
have fixed ordinary polynomial-space machines. The work bound does not
depend on the exponentially many possible witnesses. -/
noncomputable section
namespace Paper7.NativeValueOracle.SpaceCount
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf CircuitLanguages CircuitLanguages.Preparation Relativized
  ReductionLanguages CircuitEncoding.Code MainUniform Numbers
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 800000

theorem raw_position (bits_:Files.Word) (n w:ℕ) (small:n<2^w):let raw:=field w n
    (∃i:Fin raw.length,i.rev.val=BinaryIndex.value bits_ ∧ raw[i.val]=true) ↔ n.testBit (BinaryIndex.value bits_)=true:=by
  let raw:=field w n;let j:=BinaryIndex.value bits_
  have len:raw.length=w:=field_length ..
  have get (i:Fin raw.length):raw[i.val]=n.testBit i.rev.val:=by
    change (List.ofFn (FiniteThreshold.digits w n))[i.val]=_
    rw [List.getElem_ofFn,UniversalGenerator.digits_bit _ _ small]
    apply congrArg n.testBit;change w-1-i.val=raw.length-(i.val+1);omega
  constructor
  · rintro ⟨i,which,yes⟩;rw [←which,←get];exact yes
  · intro yes
    have fit:j<raw.length:=by
      by_contra no
      have bound:=small.trans_le (Nat.pow_le_pow_right (by decide:0<2) (show w≤j by omega))
      rw [Nat.testBit_lt_two_pow bound] at yes;contradiction
    let i:Fin raw.length:=⟨j,fit⟩
    refine ⟨i.rev,by rw [Fin.rev_rev],?_⟩;rw [get,Fin.rev_rev];exact yes

theorem raw_bits (F:Input→ℕ) (w:Input→ℕ) (fit:∀x,F x<2^w x)
    (fp:SpaceFile.Runs Fields.bits (fun x=>field (w x) (F x))):
    SpaceFile.Runs id (fun q=>[CountBits.oracle F q]):=by
  obtain ⟨r⟩:=RawCount.reader
  let x:=fun q:Files.Word=>Fields.word (r.parts q).2
  let p:=fun q:Files.Word=>((r.parts q).1,field (w (x q)) (F (x q)))
  have ready:Prints id (Fields.bits∘x):=r.input_.congr (fun q=>(Fields.bits_word _).symm)
  have raw:=SpaceFile.then_ (SpaceFile.ordinary ready) (SpaceFile.reindex fp x)
  have flag:SpaceFile.Runs id (fun q=>[(F (x q)).testBit (RawCount.index_ (r.parts q))]):=by
    apply SpaceFile.congr (SpaceFile.then_ (SpaceFile.both (SpaceFile.ordinary r.fields_) raw) (SpaceFile.ordinary (BinaryIndex.verdict.reindex p)))
    intro q;apply congrArg (fun b=>[b]);apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq]
    exact raw_position (r.parts q).1 (F (x q)) (w (x q)) (fit (x q))
  let both_:=fun q:Files.Word=>Files.pair [(F (x q)).testBit (RawCount.index_ (r.parts q))] q
  apply SpaceFile.around (copy id) flag
  apply (MaskFile.choose ((copy both_).second.then_ r.valid) (copy both_).first (constant both_ [false])).congr
  intro q;rw [CountBits.oracle,RawCount.correct r]
  by_cases valid:q=RawCount.source (r.parts q)
  · rw [decide_eq_true valid,if_pos rfl,if_pos valid]
  · rw [decide_eq_false valid,if_neg (by decide:false≠true),if_neg valid]

def width (c d:ℕ) (x:Input):ℕ:=c*(x.1+1)^d
theorem width_file (c d:ℕ):Prints Fields.bits (fun x=>tally (width c d x)):=by
  have count_:N Fields.bits (fun x:Input=>x.1):=(copy Fields.bits).length_.computes.congr (fun _=>congrArg tally List.length_ofFn)
  exact Capped.totalize (mul (const _ c) (BoundedSpace.constant_power d (plus count_ (const _ 1))))

theorem paths (V:Verifier) (c d:ℕ):
    SpaceFile.Runs Fields.bits (fun x=>field (width c d x+1) (ReductionLanguages.paths V c d x)):=by
  let N:=width c d
  let query:=fun p:Padding.Var N=>ReductionLanguages.pair p.1 p.2
  let yes:=fun p:Padding.Var N=>GlobalParityClockedVerifier.timed V.decider V.coefficient V.degree (query p)
  have tested:Prints (input Fields.bits N) (fun p=>[yes p]):=by
    have source_:input Fields.bits N=Fields.bits∘query:=by funext p;exact (ShortWitness.original_pair p.1 p.2).symm
    rw [source_];exact (GlobalParityClockedVerifier.simulated V.decider V.coefficient V.degree).reindex query
  apply SpaceFile.congr (original Fields.bits N yes (width_file c d) (SpaceFile.ordinary tested))
  intro x;apply congrArg (field (N x+1));apply Nat.card_congr;apply Equiv.subtypeEquivRight;intro y
  exact CNFRoot.original_clock V (ReductionLanguages.pair x y)

theorem raw_ordinary (F:Input→ℕ) (member:ReductionLanguages.SharpP F):SpaceFile.Runs id (fun q=>[CountBits.oracle F q]):=by
  obtain ⟨V,c,d,same⟩:=member
  let w:=fun x=>width c d x+1
  have small(x:Input):F x<2^w x:=by
    rw [same x];have cap:=Nat.card_le_card_of_injective (Subtype.val:{y:Fin (width c d x)→Bool//Accepts V.decider (ReductionLanguages.pair x y)}→_) Subtype.val_injective
    rw [Nat.card_fun,show Nat.card Bool=2 from by rw [Nat.card_eq_fintype_card,Fintype.card_bool],Nat.card_fin] at cap
    change _<2^(width c d x+1);rw [pow_succ];have pos:=Nat.two_pow_pos (width c d x)
    change ReductionLanguages.paths V c d x≤2^width c d x at cap;omega
  exact raw_bits F w small (SpaceFile.congr (paths V c d) (fun x=>congrArg (field (w x)) (same x).symm))
end Paper7.NativeValueOracle.SpaceCount
#print axioms Paper7.NativeValueOracle.SpaceCount.raw_bits
#print axioms Paper7.NativeValueOracle.SpaceCount.raw_ordinary
