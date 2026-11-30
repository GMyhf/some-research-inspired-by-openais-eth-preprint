import Paper7.NativeRationalD2Entries
import Paper7.NativeRationalD2Post

/-! Known-height scalar rational D6a, with arbitrary positive source
denominators. The original local evaluator receives no working precision.
Its true elapsed time occurs once per entry, and its workspace is additive.
One integer D2 request uses the same graph, followed by full CRT and exact
rational reconstruction at P=2(B+H)+3. -/
noncomputable section
namespace Paper7.NativeRationalD2
open NativeDfsActive.Storage NativeDfsControl NativeDfsControl.Files
open CircuitBlocks.Boundary.Monomial CircuitBlocks.Boundary.Monomial.SourceGraph
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] NativeNetwork.contraction NativeIntegerMonomial.contraction
  FileCall.Returns Files.Prints Batch.Measured.bare

theorem original (L:Decider) (l:Fin L.k):
    ∃D:Decider,∃o:Fin D.k,∃A e c:ℕ,∃C:ℝ,0≤C ∧
      ∀(p:Problem) (T W:ℕ),Correct L l p T W→
        let P:=A*(p.x.main+1)^e
        ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(1+(T:ℝ))*(2:ℝ)^(C*CircuitBlocks.fee p.x.g.E (degree p.x.g)) ∧
          FileCall.Returns D o (Fields.word p.x.source) (Fields.word p.output) t (P+c*W):=by
  obtain ⟨V,v,K,k,locals⟩:=entries_machine L l
  obtain ⟨Z,z,G,g,c,C,C0,contract⟩:=signed_clock timed_roots V v
  obtain ⟨D,o,B,b,finish⟩:=callback (prepared.reindex Problem.x) postprocessor Z z
  let localFee:=fun x:Given=>K*(x.main+1)^k
  let coreFee:=fun x:Given=>G*(x.request.length+(x.P+1)+1)^g
  let postFee:=fun x:Given=>B*(x.source.length+(NativeIntegerCRT.width x.budget+1)+1)^b
  have one:=Small.const Given.main 1
  have localBound:Small Given.main localFee:=(Small.same Given.main).polynomial K k
  have coreBound:Small Given.main coreFee:=
    (request_size.add (sizes.1.add one)).polynomial G g
  have postBound:Small Given.main postFee:=
    (source_size.add (sizes.2.add one)).polynomial B b
  have total:=postBound.add (coreBound.mul (localBound.add one))
  obtain ⟨A,e,pay⟩:=total.add ((Small.const _ c).mul localBound)
  refine ⟨D,o,A,e,c,C,C0,?_⟩
  intro p T W valid
  let LP:=localFee p.x
  let R:=coreFee p.x
  let H:=postFee p.x
  let P:=A*(p.x.main+1)^e
  let F:ℝ:=(2:ℝ)^(C*CircuitBlocks.fee p.x.g.E (degree p.x.g))
  let factor:ℝ:=(1+(T:ℝ))*F
  have global:(NativeNetwork.contraction (network p.x.g (entries p.sign p.magnitude))).natAbs≤2^p.x.budget:=by
    rw [evaluated];exact (answer_small p).le
  obtain ⟨t,ht,run⟩:=contract p.x.budget p.x.g p.x.source p.sign p.magnitude
    (p.x.P+1) (LP+T) (LP+W) global (fun q _ prime _=>locals p T W valid q prime)
  rw [evaluated] at run
  obtain ⟨u,hu,done⟩:=finish p t (R+c*(LP+W)) run
  have replyLength:(NativeCRTIntegerFile.file p.x.budget p.I).length=
      NativeIntegerCRT.width p.x.budget+1:=by
    simp only [NativeCRTIntegerFile.file,List.length_cons,NativeCRTMergeFile.padded,
      List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]
  rw [replyLength] at hu done
  have bound:H+R*(LP+1)+c*LP≤P:=pay p.x
  have base:R≤R*(LP+1):=Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
  have F1:1≤F:=Real.one_le_rpow (by norm_num) (mul_nonneg C0 (CircuitBlocks.fee_nonneg ..))
  have factor1:1≤factor:=(le_add_of_nonneg_right (Nat.cast_nonneg T)).trans
    (le_mul_of_one_le_right (by positivity:0≤1+(T:ℝ)) F1)
  have polynomial_time:(1+(LP+T:ℕ):ℝ)≤((LP+1:ℕ):ℝ)*(1+(T:ℝ)):=by
    exact_mod_cast (show 1+(LP+T)≤(LP+1)*(1+T) by nlinarith)
  have inner:(t:ℝ)≤((R*(LP+1):ℕ):ℝ)*factor:=by
    have h:=mul_le_mul_of_nonneg_left polynomial_time (Nat.cast_nonneg R)
    have step:=mul_le_mul_of_nonneg_right h (by linarith:0≤F)
    have time_:(t:ℝ)≤(R:ℝ)*(1+((LP+T:ℕ):ℝ))*F:=ht
    apply time_.trans
    simpa only [Nat.cast_mul,factor,mul_assoc] using step
  have clk:(u:ℝ)≤(H:ℝ)+(t:ℝ):=by exact_mod_cast hu
  have time:(u:ℝ)≤(P:ℝ)*factor:=calc
    (u:ℝ)≤(H:ℝ)+(t:ℝ):=clk
    _≤(H:ℝ)*factor+((R*(LP+1):ℕ):ℝ)*factor:=
      add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) factor1) inner
    _=((H+R*(LP+1):ℕ):ℝ)*factor:=by push_cast;ring
    _≤(P:ℝ)*factor:=mul_le_mul_of_nonneg_right (by exact_mod_cast (show H+R*(LP+1)≤P by omega))
      (by linarith)
  have space:H+(R+c*(LP+W))≤P+c*W:=by rw [Nat.mul_add];omega
  exact ⟨u,by simpa only [factor,mul_assoc] using time,space_mono done space⟩

theorem original_exact (L:Decider) (l:Fin L.k):
    ∃D:Decider,∃o:Fin D.k,∃A e c:ℕ,∃C:ℝ,0≤C ∧
      ∀(p:Problem) (T W:ℕ),Correct L l p T W→p.Z.num.natAbs≤2^p.x.B→p.Z.den≤2^p.x.B→
        let P:=A*(p.x.main+1)^e
        ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(1+(T:ℝ))*(2:ℝ)^(C*CircuitBlocks.fee p.x.g.E (degree p.x.g)) ∧
          FileCall.Returns D o (Fields.word p.x.source) (Fields.word p.output) t (P+c*W) ∧
          0<p.result.2*2^p.x.H ∧ (p.result.1:ℚ)/(p.result.2*2^p.x.H:ℕ)=p.Z:=by
  obtain ⟨D,o,A,e,c,C,C0,run⟩:=original L l
  refine ⟨D,o,A,e,c,C,C0,?_⟩;intro p T W valid numerator denominator
  obtain ⟨t,small,done⟩:=run p T W valid
  exact ⟨t,small,done,output_exact p numerator denominator⟩

end Paper7.NativeRationalD2
#print axioms Paper7.NativeRationalD2.original_exact
