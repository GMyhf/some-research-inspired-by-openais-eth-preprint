import Paper7.WilliamsCertificatePrepare

noncomputable section
namespace Paper7.WilliamsCertificate
open MainUniform MainUniform.Numbers NativeDfsControl NativeDfsControl.Files ReductionLanguages CircuitLanguages CircuitLanguages.Preparation
structure Shifted extends Scaled where
  H:ℕ
namespace Shifted
def word (a:Shifted):Word:=Files.pair (tally a.H) a.toScaled.word
def exp_ (a:Shifted):ℕ:=a.x.length/a.J+a.H
def S (a:Shifted):ℕ:=2^a.exp_
def bill (a:Shifted):ℕ:=a.word.length+a.S
theorem marked:WorkTape.Priced bill word (fun a=>mark a.x a.S):=by
  have J:N word (fun a=>a.J):=(copy word).computes.second.first
  have n:N word (fun a=>a.x.length):=(copy word).second.second.length_.computes
  have val:N word exp_:=plus (quot n J (fun a=>a.Jpos)) (copy word).computes.first
  exact mark_after (fun _=>Nat.le_add_right ..) (WorkTape.exponential word exp_ val) (copy word).computes.second.second
theorem length (a:Shifted):a.word.length=2*a.H+(2*a.J+a.x.length+1)+1:=by
  simp only [word,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,Scaled.length]
end Shifted
def allowance (J H n:ℕ):ℕ:=2*(H+J)+n+2+2^(n/J+H)
theorem shifted_prepare:∃K e:ℕ,∀J:ℕ,0<J→∀H:ℕ,∃P:Decider,∃o:Fin P.k,∃B d:ℕ,∀x:Word,
    ∃t≤B*(x.length+1)^d+1+K*(allowance J H x.length+1)^e,∃sp,FileCall.Returns P o
      (CircuitLanguages.Fields.word x) (CircuitLanguages.Fields.word (mark x (2^(x.length/J+H)))) t sp:=by
  obtain ⟨D,o,K,e,run⟩:=Shifted.marked;refine ⟨K,e,?_⟩;intro J jp H
  let g:=fun x:Word=>(⟨⟨J,jp,x⟩,H⟩:Shifted)
  have prep:Computes (id:Word→Word) (Shifted.word∘g):=(constant _ (tally H)).computes.both
    ((constant _ (tally J)).computes.both (copy id).computes)
  obtain ⟨F,j,B,d,put⟩:=prep;refine ⟨call F j D,slot j o,B,d,?_⟩;intro x
  obtain ⟨t,ht,r⟩:=put x;obtain ⟨u,hu,h⟩:=run (g x)
  obtain ⟨v,hv,last_⟩:=FileCall.executed F j D o _ _ _ _ _ _ _ r h
  have equal:(g x).bill=allowance J H x.length:=by
    rw [Shifted.bill,Shifted.length];change 2*H+(2*J+x.length+1)+1+2^(x.length/J+H)=_;unfold allowance;ring
  change u≤K*((g x).bill+1)^e at hu;rw [equal] at hu
  exact ⟨v,hv.trans (Nat.add_le_add (Nat.add_le_add_right ht 1) hu),_,last_⟩
end Paper7.WilliamsCertificate
#print axioms Paper7.WilliamsCertificate.shifted_prepare
