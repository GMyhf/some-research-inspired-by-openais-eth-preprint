import Paper7.NativeDfsFileArguments
import Paper7.NativeDfsSavedContinuation
/-! A polynomial request and continuation surround one actual run of
an arbitrary bare-file evaluator. The evaluator's time is charged
once and its work space appears additively with caller storage. -/
noncomputable section
namespace Paper7.NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages FiniteControl

theorem space_mono {D:Decider} {o:Fin D.k} {x y:Input} {t W Z:ℕ} (h:FileCall.Returns D o x y t W) (le:W≤Z):
    FileCall.Returns D o x y t Z:=by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro j hj i;have e:=h.2.2.2 j hj i;have ord:(W:ℤ)≤(Z:ℤ):=by exact_mod_cast le
  exact ⟨(neg_le_neg ord).trans e.1,e.2.trans ord⟩

theorem Prints.returns {α:Type u} {a b:α→Word} (p:Prints a b):
    ∃D:Decider,∃o:Fin D.k,∃C e:ℕ,∀i,∃t≤C*((a i).length+1)^e,
      FileCall.Returns D o (Fields.word (a i)) (Fields.word (b i)) t t:=by
  obtain ⟨D,o,F,A,e,clk,correct⟩:=p;refine ⟨D,o,A,e,?_⟩;intro i
  obtain ⟨t,le,h⟩:=clk (Fields.word (a i));rw [correct] at h
  exact ⟨t,le,FileCall.from_clock _ _ _ _ _ h⟩

theorem callback {α:Type u} {a request answer result:α→Word} (before:Prints a request)
    (after_:Prints (fun i=>pair (answer i) (a i)) result) (D:Decider) (d:Fin D.k):
    ∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀i t W,
      FileCall.Returns D d (Fields.word (request i)) (Fields.word (answer i)) t W →
      let P:=C*((a i).length+(answer i).length+1)^e
      ∃u≤P+t,FileCall.Returns Z o (Fields.word (a i)) (Fields.word (result i)) u (P+W):=by
  obtain ⟨A,k,B,d1,prepare⟩:=before.returns;obtain ⟨R,r,H,d2,resume_⟩:=after_.returns
  have poly_:PolyBound (fun n=>3*n+20+B*(n+1)^d1+H*(3*n+2)^d2+7*n):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,poly⟩:=poly_;refine ⟨FileCall.continuation A k D d R,FileCall.endPort A k D d R r,C,e,?_⟩
  intro i t W ext
  let n:=(a i).length+(answer i).length;let P:=C*(n+1)^e
  obtain ⟨p,hp,pre⟩:=prepare i;obtain ⟨z,hz,post⟩:=resume_ i
  have lens:(pair (answer i) (a i)).length=2*(answer i).length+(a i).length+1:=by
    change (Fields.unary _++(_++_)).length=_
    rw [List.length_append,List.length_append,ResidueSegments.unary_length];omega
  rw [lens] at hz
  have A0:(a i).length≤n:=Nat.le_add_right ..;have A1:(answer i).length≤n:=Nat.le_add_left ..
  have zcap:z≤H*(3*n+2)^d2:=hz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have pcap:p≤B*(n+1)^d1:=hp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have pe:3*n+20+B*(n+1)^d1+H*(3*n+2)^d2+7*n≤P:=poly n
  have post':FileCall.Returns R r (Fields.word (Counter.Tagged.pairWord (Fields.bits (Fields.word (answer i))) (Fields.bits (Fields.word (a i))))) (Fields.word (result i)) z z:=by simpa only [Fields.bits_word] using post
  obtain ⟨u,hu,run_⟩:=FileCall.resumed A k D d R r _ _ _ _ p t z p W z pre ext post'
  change u≤3*(a i).length+5+p+t+z+(5*(answer i).length+2*(a i).length+6)+4 at hu
  refine ⟨u,by change u≤P+t;omega,space_mono run_ ?_⟩
  change max (max (3*(a i).length+5) (max p W)+(5*(answer i).length+2*(a i).length+6)) z≤P+W
  omega
end Paper7.NativeDfsControl.Files
#print axioms Paper7.NativeDfsControl.Files.callback
