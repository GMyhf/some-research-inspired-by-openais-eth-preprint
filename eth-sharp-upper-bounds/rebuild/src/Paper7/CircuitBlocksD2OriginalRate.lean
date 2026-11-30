import Paper7.CircuitBlocksD2OriginalProgram
import Paper7.CircuitBlocksRate

/-! Propagate the true root edge/degree exponent through every odd prime,
all candidate parsing and the signed CRT. The scale has no dependence on
the prime, its truncation length or the answer precision. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork.BareGraph CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

attribute [local irreducible] NativeIntegerMonomial.residue coefficient problem NativeDfsActive.Direct.Problem.valid NativeNetwork.contraction NativeIntegerMonomial.contraction FileCall.Returns
set_option maxHeartbeats 400000 in
theorem whole_rate (D:Decider) (o:Fin D.k) (K k cW:ℕ) (C:ℝ) (nonneg:0≤C):
    ∃Z:Decider,∃out:Fin Z.k,∃A e:ℕ,∀(B:ℕ) (g:Data) (archive:Word) (f:Entry g) (height T W:ℕ),
      (NativeNetwork.contraction (network g f)).natAbs≤2^B→
      (∀q<NativeD2ReplySource.count B,∀_prime:q.Prime,q≠2→
        let z:Task:=⟨g,q,archive⟩
        let S:=K*((source z).length+height+1)^k
        ∃t:ℕ,(t:ℝ)≤(S:ℝ)*(1+(T:ℝ))*(2:ℝ)^(C*CircuitBlocks.fee g.E (degree g)) ∧
          FileCall.Returns D o (Fields.word (source z)) (Fields.word (Batch.littleReply (value g f) q)) t (S+cW*W))→
      let x:=Batch.Measured.bare (container B g archive);let P:=A*(x.length+height+1)^e
      ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(1+(T:ℝ))*(2:ℝ)^(C*CircuitBlocks.fee g.E (degree g)) ∧
        FileCall.Returns Z out (Fields.word x)
          (Fields.word (NativeCRTIntegerFile.file B (NativeNetwork.contraction (network g f)))) t (P+16*cW*W):=by
  obtain ⟨Z,out,J,j,run_⟩:=Batch.Measured.complete D o
  let common:=fun n=>K*(Batch.itemRoom n+n+1)^k
  let post:=fun n=>J*(n+1)^j
  have poly:PolyBound (fun n=>2*(post n*(1+common n))+post n+16*common n):=by
    dsimp only [common,post,Batch.itemRoom,NativeD2ReplySource.count,NormalBarrier.Isolation.cap]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,price⟩:=poly;refine ⟨Z,out,A,e,?_⟩
  intro B g archive f height T W bound single
  let u:=container B g archive;let x:=Batch.Measured.bare u;let n:=x.length+height
  let fs:=weighted B g archive f bound;let P:=A*(n+1)^e
  let F:ℝ:=(2:ℝ)^(C*CircuitBlocks.fee g.E (degree g))
  let r:=⌈F⌉₊;let ticks:=common n*(1+T)*r
  have F1:1≤F:=Real.one_le_rpow (by norm_num) (mul_nonneg nonneg (CircuitBlocks.fee_nonneg ..))
  have embed:F≤(r:ℝ):=Nat.le_ceil F
  have rp:1≤r:=by exact_mod_cast F1.trans embed
  have rsmall:(r:ℝ)≤2*F:=by have t:=Nat.ceil_lt_add_one (show 0≤F by linarith);dsimp only [r];linarith
  have nbig:x.length≤n:=Nat.le_add_right ..
  have qle:NativeD2ReplySource.count x.length≤NativeD2ReplySource.count n:=
    Nat.add_le_add_right (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right nbig 2) 2)) 1
  have mul:=Nat.mul_le_mul nbig qle
  have fits:Batch.itemRoom x.length≤Batch.itemRoom n:=by dsimp only [Batch.itemRoom];omega
  have calls (q:ℕ) (hq:q<Batch.Measured.N u) (prime:q.Prime) (odd:q≠2):
      ∃t≤ticks,FileCall.Returns D o (Fields.word (Batch.Measured.candidate ⟨u,q⟩))
        (Fields.word (Batch.littleReply fs.w q)) t (common n+cW*W):=by
    let z:Task:=⟨g,q,archive⟩;let S:=K*((source z).length+height+1)^k
    obtain ⟨t,ht,ok⟩:=single q hq prime odd
    have length_:(source z).length≤Batch.itemRoom n:=by
      unfold source Fields.bits;rw [List.length_ofFn]
      apply (Batch.item_fits B g.E g.V g.H q (content z) hq).trans
      simpa only [x,Batch.Measured.bare,Fields.bits,List.length_ofFn] using fits
    have hheight:height≤n:=Nat.le_add_left ..
    have cap:S≤common n:=Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by omega) k)
    change (t:ℝ)≤(S:ℝ)*(1+(T:ℝ))*F at ht
    have first:(S:ℝ)*(1+(T:ℝ))≤(common n:ℝ)*(1+(T:ℝ)):=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) (by positivity)
    have nonnegCommon:0≤(common n:ℝ)*(1+(T:ℝ)):=mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one (Nat.cast_nonneg _))
    have real_:(t:ℝ)≤(common n:ℝ)*(1+(T:ℝ))*(r:ℝ):=
      ht.trans (mul_le_mul first embed (zero_le_one.trans F1) nonnegCommon)
    have num:(t:ℝ)≤(ticks:ℝ):=by simpa only [ticks,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using real_
    exact ⟨t,Nat.cast_le.mp num,space_mono ok (Nat.add_le_add_right cap _)⟩
  obtain ⟨t,ht,ok⟩:=run_ fs ticks (common n+cW*W) calls
  let H:=J*(x.length+1)^j
  have h:H≤post n:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right nbig 1) _)
  have cap:2*(post n*(1+common n))+post n+16*common n≤P:=price n
  have prep:H+16*common n≤P:=by omega
  have clock:2*(post n*(1+common n))≤P:=by omega
  have add:1+ticks≤(1+common n)*(1+T)*r:=by
    have large:1≤(1+T)*r:=by exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have split_:(1+common n)*(1+T)*r=(1+T)*r+ticks:=by dsimp only [ticks];ring
    rw [split_];omega
  change t≤H*(1+ticks) at ht
  have integral:t≤(post n*(1+common n))*(1+T)*r:=(ht.trans (Nat.mul_le_mul h add)).trans_eq (by ring)
  have left:(t:ℝ)≤((post n*(1+common n):ℕ):ℝ)*(1+(T:ℝ))*(r:ℝ):=by exact_mod_cast integral
  have scaled:(2:ℝ)*((post n*(1+common n):ℕ):ℝ)≤(P:ℝ):=by exact_mod_cast clock
  have cost:(t:ℝ)≤(P:ℝ)*(1+(T:ℝ))*F:=by
    apply left.trans
    calc ((post n*(1+common n):ℕ):ℝ)*(1+(T:ℝ))*(r:ℝ)≤((post n*(1+common n):ℕ):ℝ)*(1+(T:ℝ))*(2*F):=
          mul_le_mul_of_nonneg_left rsmall (mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one (Nat.cast_nonneg _)))
         _=(2*((post n*(1+common n):ℕ):ℝ))*(1+(T:ℝ))*F:=by ring
         _≤(P:ℝ)*(1+(T:ℝ))*F:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right scaled (add_nonneg zero_le_one (Nat.cast_nonneg _))) (zero_le_one.trans F1)
  have numeral:Batch.Measured.numeral fs=NativeCRTIntegerFile.file B (NativeNetwork.contraction (network g f)):=
    congrArg (NativeCRTIntegerFile.file B) (integer_value g f)
  rw [numeral] at ok
  exact ⟨t,cost,space_mono ok (calc H+16*(common n+cW*W)=(H+16*common n)+(16*cW)*W:=by ring
                                   _≤P+(16*cW)*W:=Nat.add_le_add_right prep _)⟩

end Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.whole_rate

