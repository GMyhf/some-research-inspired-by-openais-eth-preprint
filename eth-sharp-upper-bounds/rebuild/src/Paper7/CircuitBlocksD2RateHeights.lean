import Paper7.CircuitBlocksD2RateInputs

/-! The local-height presentation is charged on M+B+the explicit original
description. Reading the entire original height list and preparing the CRT
request adds a single preprocessing polynomial, independent of every q. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Heights
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Batch.Measured.bare NativeIntegerMonomial.residue coefficient problem NativeDfsActive.Direct.Problem.valid NativeNetwork.contraction NativeIntegerMonomial.contraction FileCall.Returns Fields.word NativeCRTIntegerFile.file network

theorem output_bound (j:Given) (f:Entry j.g) (height:∀σ i,(f i (ports j σ i)).natAbs≤2^(j.bounds i)):
    (NativeNetwork.contraction (network j.g f)).natAbs≤2^(budget j):=by
  rw [←integer_value j.g f]
  apply NativeIntegerMonomial.printed_bound (value j.g f) j.bounds;intro i σ
  rw [actual_value (z:=⟨j.g,0,[]⟩)];unfold problem;exact height σ i

private theorem overhead {u t H Q:ℕ} {F:ℝ} (one_:1≤F) (pre:u≤H+1+t) (clock:(t:ℝ)≤(Q:ℝ)*F):
    (u:ℝ)≤((H+1+Q:ℕ):ℝ)*F:=by
  have h:(H:ℝ)+1≤((H:ℝ)+1)*F:=le_mul_of_one_le_right (add_nonneg (Nat.cast_nonneg _) zero_le_one) one_
  have init:(u:ℝ)≤(H:ℝ)+1+(t:ℝ):=by exact_mod_cast pre
  apply init.trans;apply (add_le_add h clock).trans_eq
  push_cast;ring

set_option maxHeartbeats 400000 in
theorem source_rate (roots:TimedRoots) (D:Decider) (o:Fin D.k):∃Z:Decider,∃out:Fin Z.k,∃A e c:ℕ,∃C:ℝ,0≤C ∧
    ∀(j:Given) (f:Entry j.g) (T W:ℕ),
      (∀σ i,(f i (ports j σ i)).natAbs≤2^(j.bounds i))→RealEntries j f D o T W→
      let P:=A*(j.g.E+budget j+description j.g j.archive+1)^e
      ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(1+(T:ℝ))*(2:ℝ)^(C*CircuitBlocks.fee j.g.E (degree j.g)) ∧
        FileCall.Returns Z out (Fields.word (source j))
          (Fields.word (NativeCRTIntegerFile.file (budget j) (NativeNetwork.contraction (network j.g f)))) t (P+c*W):=by
  obtain ⟨F,d,B,b,c,C,C0,run_⟩:=signed_clock roots D o
  obtain ⟨Z,out,K,k,send⟩:=forward prepared F d
  have poly:PolyBound (fun n=>K*(16*(n+1)+1)^k+1+B*(34*(n+1))^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,bill⟩:=poly;refine ⟨Z,out,A,e,c,C,C0,?_⟩
  intro j f T W height local_
  have b':(NativeNetwork.contraction (network j.g (entries (signed f) (digits f)))).natAbs≤2^(budget j):=by
    rw [decoded];exact output_bound j f height
  obtain ⟨t,ht,run⟩:=run_ (budget j) j.g j.archive (signed f) (digits f) (budget j) T W b'
    (fun q _ prime _=>local_bound j f height q prime D o T W local_)
  rw [decoded f,item_same] at run;rw [item_same] at ht
  let x:=(Batch.Measured.bare ∘ item) j;let n:=j.g.E+budget j+description j.g j.archive
  let Q:=B*(x.length+budget j+1)^b;let H:=K*((source j).length+1)^k;let P:=A*(n+1)^e
  let y:=Fields.word (NativeCRTIntegerFile.file (budget j) (NativeNetwork.contraction (network j.g f)))
  have norm:FileCall.Returns F d (Fields.word ((Batch.Measured.bare ∘ item) j)) y t (Q+c*W):=run
  obtain ⟨u,hu,ret⟩:=send j y t (Q+c*W) norm
  have a:(source j).length≤16*(n+1):=height_source_size j
  have xsize:x.length≤32*(n+1):=by
    have z:=residue_source_size (budget j) j.g j.archive
    rw [item_same] at z;exact z
  have bsize:budget j≤n:=by dsimp only [n];omega
  have q:Q≤B*(34*(n+1))^b:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (by omega) b)
  have h:H≤K*(16*(n+1)+1)^k:=Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.add_le_add_right a 1) k)
  have cheap:H+1+Q≤P:=(Nat.add_le_add (Nat.add_le_add_right h 1) q).trans (bill n)
  let bulk:ℝ:=(1+(T:ℝ))*(2:ℝ)^(C*CircuitBlocks.fee j.g.E (degree j.g))
  have big:1≤bulk:=by
    have r:=Real.one_le_rpow (by norm_num:1≤(2:ℝ)) (mul_nonneg C0 (CircuitBlocks.fee_nonneg j.g.E (degree j.g)))
    have s:1≤1+(T:ℝ):=le_add_of_nonneg_right (Nat.cast_nonneg _)
    exact one_le_mul_of_one_le_of_one_le s r
  have clock:(t:ℝ)≤(Q:ℝ)*bulk:=by
    change (t:ℝ)≤(Q:ℝ)*(1+(T:ℝ))*_ at ht
    simpa only [bulk,mul_assoc] using ht
  have total:=overhead big (show u≤H+1+t from hu) clock
  refine ⟨u,?_,space_mono ret (show max H (Q+c*W)≤P+c*W by omega)⟩
  change (u:ℝ)≤(P:ℝ)*(1+(T:ℝ))*_
  rw [mul_assoc];exact total.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cheap) (zero_le_one.trans big))

end Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Heights
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Heights.source_rate

