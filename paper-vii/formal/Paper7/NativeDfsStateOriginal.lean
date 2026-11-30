import Paper7.NativeDfsStateDriver
import Paper7.NativeDfsExchangeEncoding

/-! A single fixed ordinary two-track machine from the bare initial
word to the bare final word. Its caller never supplies a live
interpreter, a stack on another tape, an iteration count, or a
space bound to the physical finite control. -/
namespace Paper7.NativeDfsControl.Exchange.Controller
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation FiniteControl ReductionLanguages
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

theorem original (D:Decider) (o:Fin D.k):
    ∃Z:Decider,∃a:Fin Z.k,∃C e:ℕ,∀(n:ℕ) (states:ℕ→Bits) (T W:ℕ→ℕ) (bit:ℕ→Bool),
      Runs D o n states T W bit→
      let fixed:=C*((states 0).length+(states n).length+1)^e
      ∃t≤fixed+spent states T n,FileCall.Returns Z a (Fields.word (states 0)) (Fields.word (states n)) t
        (max fixed (spaceAt states W n)):=by
  obtain ⟨L,l,f,A,i,load,started⟩:=Encoding.prep
  obtain ⟨R,r,g,B,j,flush,ended⟩:=Encoding.export_
  have fee_:PolyBound (fun N=>A*(N+1)^i+B*(2*N+4)^j+4):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,poly⟩:=fee_
  refine ⟨call (call L l (device D o)) (Preparation.slot l (output D o)) R,
    Preparation.slot (Preparation.slot l (output D o)) r,C,e,?_⟩
  intro n states T W bit live
  let x:=states 0;let y:=states n;let N:=x.length+y.length
  let P:=C*(N+1)^e
  obtain ⟨u,hu,ready,lh,lf⟩:=load (Fields.word x)
  have src:=FileCall.from_clock L l (Fields.word x) (f (Fields.word x)) u ⟨ready,lh,lf⟩
  rw [started] at src
  obtain ⟨v,hv,used⟩:=framed D o n states T W bit live
  obtain ⟨w,hw,middle⟩:=FileCall.executed L l (device D o) (output D o) _ _ _ _ _ _ _ src used
  obtain ⟨z,hz,stop,rh,rf⟩:=flush (Fields.word (Encoding.source true y))
  have ret:=FileCall.from_clock R r (Fields.word (Encoding.source true y)) _ z ⟨stop,rh,rf⟩
  rw [ended] at ret
  obtain ⟨t,ht,full⟩:=FileCall.executed _ _ R r _ _ _ _ _ _ _ middle ret
  have py:N≥y.length:=Nat.le_add_left ..
  have px:N≥x.length:=Nat.le_add_right ..
  have sx:u≤A*(N+1)^i:=hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right px 1) _))
  have sy:z≤B*(2*N+4)^j:=by
    have cellSize:(Fields.word (Encoding.source true y)).1=2*y.length+3:=Encoding.length_ .. 
    rw [cellSize] at hz;exact hz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have bound:A*(N+1)^i+B*(2*N+4)^j+4≤P:=poly N
  refine ⟨t,by change t≤P+_;omega,full.1,full.2.1,full.2.2.1,?_⟩
  have dominates:max (max u (max 2 (spaceAt states W n))) z≤max P (spaceAt states W n):=by omega
  have order:((max (max u (max 2 (spaceAt states W n))) z:ℕ):ℤ)≤((max P (spaceAt states W n):ℕ):ℤ):=by
    exact_mod_cast dominates
  intro q hq p
  have limits:=full.2.2.2 q hq p
  exact ⟨(neg_le_neg order).trans limits.1,limits.2.trans order⟩

end Paper7.NativeDfsControl.Exchange.Controller
#print axioms Paper7.NativeDfsControl.Exchange.Controller.original
