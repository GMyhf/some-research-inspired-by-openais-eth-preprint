import Paper7.NativeDfsFileForward
import Paper7.CircuitLanguageDecoderTape
/-! The length of an actually printed request is charged to its own
source. An independently bounded search on that request has the
same multiplicative search factor after composing the printer. -/
namespace Paper7.NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem Prints.size_bound {α:Type u} {src target:α→Word} (obj:Prints src target):
    ∃C e:ℕ,∀x,(target x).length≤C*((src x).length+1)^e:=by
  obtain ⟨D,o,F,A,b,clk,pr⟩:=obj
  have q:PolyBound (fun n=>n+A*(n+1)^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,cost⟩:=q
  refine ⟨C,e,?_⟩;intro x
  have h:=Decoder.size (clk (Fields.word (src x)))
  rw [pr] at h;exact h.trans (cost (src x).length)

theorem after_search {α:Type u} {src req out:α→Word} (pr:Prints src req) (count:α→ℕ)
    (D:Decider) (d:Fin D.k) (J h:ℕ) (solve:∀x,let fee:=J*((req x).length+1)^h
      ∃t≤(count x+1)*fee,FileCall.Returns D d (Fields.word (req x)) (Fields.word (out x)) t fee):
    ∃Z:Decider,∃z:Fin Z.k,∃A e:ℕ,∀x,let P:=A*((src x).length+1)^e
      ∃u≤(count x+1)*P,FileCall.Returns Z z (Fields.word (src x)) (Fields.word (out x)) u P:=by
  obtain ⟨Z,z,B,k,pass⟩:=forward pr D d
  obtain ⟨C,i,lens⟩:=pr.size_bound
  have q:PolyBound (fun n=>B*(n+1)^k+1+J*(C*(n+1)^i+1)^h):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,poly⟩:=q;refine ⟨Z,z,A,e,?_⟩;intro x
  let n:=(src x).length;let local_:=J*((req x).length+1)^h;let P:=A*(n+1)^e;let prep:=B*(n+1)^k+1
  obtain ⟨t,ht,done_⟩:=solve x
  obtain ⟨u,hu,ret⟩:=pass x _ t _ done_
  have bound:local_≤J*(C*(n+1)^i+1)^h:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (lens x) 1) _)
  have price:prep+local_≤P:=((Nat.add_le_add_left bound prep).trans (poly n))
  have repeated:prep≤(count x+1)*prep:=Nat.le_mul_of_pos_left prep (Nat.zero_lt_succ _)
  have cap:=Nat.mul_le_mul_left (count x+1) price
  rw [Nat.mul_add] at cap
  refine ⟨u,?_,space_mono ret ?_⟩
  · change t≤(count x+1)*local_ at ht;change u≤prep+t at hu;change u≤(count x+1)*P;omega
  · change max (B*(n+1)^k) local_≤P;dsimp only [prep] at price;omega
end Paper7.NativeDfsControl.Files
#print axioms Paper7.NativeDfsControl.Files.after_search
