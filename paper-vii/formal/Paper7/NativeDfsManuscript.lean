import Paper7.NativeDfsOriginalRate
import Paper7.NativeDfsOriginalIncidences
/-! The D1 theorem at the bare incidence interface. It reads every
edge, computes its actual maximum degree and uses the edge count as the
scale. At precision zero the complete output really is the empty file.
The original jet length is entirely independent of the root precision. -/
noncomputable section
namespace Paper7.NativeDfsActive.History.Raw
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem prepared:Prints Input.source (fun a=>decide (a.g.p=0)::a.job.source):=by
  have precision:Prints Input.source (fun a=>tally a.g.p):=field 3
  have flag:=precision.ifEmpty (constant Input.source [true]) (constant Input.source [false])
  apply (flag.append complete).congr;intro a;by_cases h:a.g.p=0 <;> simp [tally,h]

theorem empty_output (a:Input) (zero:a.g.p=0):a.job.answer=[]:=by
  apply List.length_eq_zero_iff.mp
  rw [Direct.Problem.answer,PermissionCoordinateInput.bytes]
  change a.g.ell*a.g.p=0;rw [zero,Nat.mul_zero]

theorem manuscript (D:Decider) (d:Fin D.k) (c:ℕ):∃Z:Decider,∃o:Fin Z.k,∃A e K:ℕ,∀(a:Input) (T W:ℕ),
    0<a.g.ell→a.g.p≤c*(a.g.E+1)→a.job.valid D d T W→
    let P:=A*(a.g.E+a.g.ell+declarationSize a.g+1)^e
    ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(T+1:ℕ)*(2:ℝ)^((K:ℝ)*CircuitBlocks.fee a.g.E (maximum a.g)) ∧
      FileCall.Returns Z o (Fields.word a.source) (Fields.word a.job.answer) t (P+4096*W):=by
  obtain ⟨S,i,A,e,K,run_⟩:=timed D d 1 c
  obtain ⟨E,i₀,B,b,blank⟩:=(constant (fun a:Input=>a.job.source) []).computes
  let active:Routine:=⟨S,i⟩;let empty:Routine:=⟨E,i₀⟩
  obtain ⟨choose,J,j,pick⟩:=marked active empty
  obtain ⟨Z,o,F,f,send⟩:=forward prepared choose.device choose.out
  obtain ⟨H,k,measure⟩:=input_polynomial c
  let sz:=fun N=>H*(N+1)^k
  let branch:=fun N=>A*(sz N+1)^e+B*(sz N+1)^b
  let tag:=fun N=>J*(sz N+1)^j
  let input:=fun N=>F*(sz N+1)^f
  have poly_:PolyBound (fun N=>input N+1+tag N+branch N):=by
    dsimp only [branch,input,tag,sz]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨V,v,total⟩:=poly_;refine ⟨Z,o,V,v,K,?_⟩;intro a T W ell prec valid
  let N:=manuscriptSize a.g;let P:=V*(N+1)^v;let fct:=Rate.gain K a.g.E (maximum a.g)
  have deg:a.g.delta≤a.g.E:=by rw [a.degree];exact max_le (peak_le _) (peak_le _)
  have n:a.job.source.length≤sz N:=measure a.g a.scale deg prec
  have raw: a.source.length≤sz N:=(short a).trans n
  have ok:input N+1+tag N+branch N≤P:=total N
  have m_:1≤(T+1:ℕ)*fct:=one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.le_add_left 1 T) (Rate.gain_one ..)
  have go:∃t:ℕ,(t:ℝ)≤(branch N:ℝ)*(T+1:ℕ)*fct ∧
      (if decide (a.g.p=0) then empty else active).takes a.job.source a.job.answer t (branch N+4096*W):=by
    by_cases zero:a.g.p=0
    · rw [if_pos (decide_eq_true zero),empty_output a zero]
      obtain ⟨t,ht,r⟩:=blank a
      have bound:B*(a.job.source.length+1)^b≤branch N:=(Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right n 1) b)).trans (Nat.le_add_left ..)
      refine ⟨t,?_,space_mono r (bound.trans (Nat.le_add_right ..))⟩
      rw [mul_assoc];exact (Nat.cast_le.mpr (ht.trans bound)).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) m_)
    · rw [if_neg (by simpa only [decide_eq_true_eq] using zero)]
      have cap:a.g.p≤c*(a.g.s+1):=by rw [a.scale];exact prec
      obtain ⟨t,ht,r⟩:=run_ a.job T W (original_bounds a.g a.edges a.scale a.degree (Nat.pos_of_ne_zero zero) ell) cap valid
      have bound:A*(a.job.source.length+1)^e≤branch N:=(Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right n 1) e)).trans (Nat.le_add_right ..)
      refine ⟨t,?_,space_mono r (Nat.add_le_add_right bound _)⟩
      change (t:ℝ)≤(A*(a.job.source.length+1)^e:ℕ)*(T+1:ℕ)*Rate.gain K a.g.s a.g.delta at ht
      rw [a.scale,a.degree] at ht
      exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound) (Nat.cast_nonneg _)) (zero_le_one.trans (Rate.gain_one ..)))
  obtain ⟨t,ht,r⟩:=go
  obtain ⟨u,hu,next⟩:=pick (decide (a.g.p=0)) _ _ _ _ r
  obtain ⟨z,hz,done_⟩:=send a _ _ _ next
  let s:=J*(a.job.source.length+1)^j;let v_:=F*(a.source.length+1)^f
  have t1:s≤tag N:=Nat.mul_le_mul_left J (Nat.pow_le_pow_left (Nat.add_le_add_right n 1) j)
  have t2:v_ ≤ input N:=Nat.mul_le_mul_left F (Nat.pow_le_pow_left (Nat.add_le_add_right raw 1) f)
  change u≤s+t at hu;change z≤v_+1+u at hz
  have paid:z≤Rate.localTime P T K a.g.E (maximum a.g):=Rate.add_clock ok (by omega) ht
  refine ⟨z,(Nat.cast_le.mpr paid).trans (Rate.local_le ..),?_⟩
  apply space_mono done_
  change max v_ (s+(branch N+4096*W))≤P+4096*W
  omega

end Paper7.NativeDfsActive.History.Raw
#print axioms Paper7.NativeDfsActive.History.Raw.manuscript
