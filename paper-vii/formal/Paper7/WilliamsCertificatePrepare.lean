import Paper7.WilliamsCertificateMedia

noncomputable section
namespace Paper7.WilliamsCertificate
open MainUniform MainUniform.Numbers NativeDfsControl NativeDfsControl.Files NativeValueOracle.Capped
open ReductionLanguages CircuitLanguages CircuitLanguages.Preparation
theorem mark_after {α:Type} {src x:α→Word} {n bill:α→ℕ} (base:∀a,(src a).length≤bill a)
    (prep:WorkTape.Priced bill src (fun a=>tally (n a))) (original:Computes src x):
    WorkTape.Priced bill src (fun a=>mark (x a) (n a)):=by
  let mid:=fun a=>Files.pair (tally (n a)) (src a)
  have ctx:Computes mid (src):=(copy mid).computes.second
  have raw:Computes mid x:=ctx.then_ original
  have tail:Computes mid (fun a=>suffix_ (x a)):=WilliamsTableau.Fields.rev (raw.both (constant mid []).computes)
  exact WorkTape.read_after (WorkTape.preserve prep base) base
    ((copy mid).computes.first.append ((constant mid [false]).computes.append tail))
theorem polynomial_prepare (M d:ℕ):WorkTape.Priced List.length (id:Word→Word) (fun x=>mark x (M*(x.length+1)^d)):=by
  have n:N (id:Word→Word) List.length:=(copy id).length_.computes
  have num:=mul (const (id:Word→Word) M) (timesPower d (plus n (const id 1)))
  exact mark_after (fun _=>le_rfl) (WorkTape.accounted num (fun _=>le_rfl)) (copy id).computes
structure Scaled where
  J:ℕ
  Jpos:0<J
  x:Word
namespace Scaled
def word (a:Scaled):Word:=Files.pair (tally a.J) a.x
def exponent (a:Scaled):ℕ:=a.x.length/a.J
def S (a:Scaled):ℕ:=2^a.exponent
def bill (a:Scaled):ℕ:=a.word.length+a.S
theorem marked:WorkTape.Priced bill word (fun a=>mark a.x a.S):=by
  have div_:N word exponent:=quot (copy word).second.length_.computes (copy word).computes.first Jpos
  exact mark_after (fun _=>Nat.le_add_right ..) (WorkTape.exponential word exponent div_) (copy word).computes.second
theorem length (a:Scaled):a.word.length=2*a.J+a.x.length+1:=by simp only [word,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate]
end Scaled
theorem exponential_prepare:∃K e:ℕ,∀J:ℕ,0<J→∃P:Decider,∃o:Fin P.k,∃B d:ℕ,∀x:Word,
    let N:=2^(x.length/J)
    ∃t≤B*(x.length+1)^d+1+K*(2*J+x.length+1+N+1)^e,∃sp,FileCall.Returns P o
      (CircuitLanguages.Fields.word x) (CircuitLanguages.Fields.word (mark x N)) t sp:=by
  obtain ⟨D,o,K,e,uniform⟩:=Scaled.marked;refine ⟨K,e,?_⟩;intro J pos
  let g:=fun x:Word=>(⟨J,pos,x⟩:Scaled)
  have front:Computes (id:Word→Word) (Scaled.word∘g):=(constant _ (tally J)).computes.both (copy id).computes
  obtain ⟨F,j,B,d,installed⟩:=front;refine ⟨call F j D,slot j o,B,d,?_⟩;intro x;dsimp only
  obtain ⟨u,hu,ready⟩:=installed x;obtain ⟨v,hv,result⟩:=uniform (g x)
  obtain ⟨t,ht,sp⟩:=FileCall.executed F j D o _ _ _ _ _ _ _ ready result
  have val:(g x).bill=2*J+x.length+1+2^(x.length/J):=by rw [Scaled.bill,Scaled.length];rfl
  change v≤K*((g x).bill+1)^e at hv;rw [val] at hv
  exact ⟨t,ht.trans (Nat.add_le_add (Nat.add_le_add_right hu 1) hv),_,sp⟩
end Paper7.WilliamsCertificate
#print axioms Paper7.WilliamsCertificate.polynomial_prepare
#print axioms Paper7.WilliamsCertificate.exponential_prepare
