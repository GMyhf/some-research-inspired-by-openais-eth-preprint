import Paper7.WordClassAdvice
import Paper7.WordClassUniformEquivalence
import Paper7.CircuitLanguageShortWitness

noncomputable section
namespace Paper7.WordClass.Advice
open NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation WordSimulation.MultiTape Physical
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 900000

def OutputCircuits {α:Type} (s:α→W) (q:ℕ→ℕ) (f:(a:α)→Fin (q (s a).length)→Bool):Prop:=
  ∃c:(n:ℕ)→Block (Fin n) (Fin (q n)),PolyBound (fun n=>n+q n+(c n).gates) ∧
    ∀a,(c (s a).length).run (s a).get=f a

def outPort (D:Decider) (o:Fin D.k) (u t:ℕ) (fit:q≤t) (j:Fin q):Window D.q D.k 2 (windowSize u t):=
  .inr (.inr ((o,⟨t+j.val,by unfold windowSize;omega⟩),0))

theorem of_advice {s:α→W} {q:ℕ→ℕ} (qs:PolyBound q) {f:(a:α)→Fin (q (s a).length)→Bool}
    (given:Advised s (fun a=>List.ofFn (f a))):OutputCircuits s q f:=by
  obtain ⟨ad,ads,printer⟩:=given
  let alt:=fun a=>Files.pair (ad (s a).length) (s a)
  have swapped:Prints alt (fun a=>List.ofFn (f a)):=((copy alt).second.both (copy alt).first).then_ printer
  unfold Prints at swapped
  obtain ⟨D,o,g,A,e,clk,works⟩:=swapped
  have stops:HaltsWithin D (fun n=>A*(n+1)^e):=by
    intro x
    obtain ⟨t,le,stopped,_,_⟩:=clk x
    exact ⟨t,le,stopped⟩
  let V:Verifier:=⟨D,A,e,stops⟩
  let u:=fun n=>((ad n).length+1)+((ad n).length+n)
  let t:=fun n=>A*(u n+1)^e+q n
  let c:=fun n=>(tableau D.machine (V.source (Fields.word (ad n)) n) (t n)).project
    (outPort D o (u n) (t n) (show q n≤t n by dsimp [t];omega))
  have us:PolyBound u:=(ads.add (PolyBound.constant 1)).add (ads.add PolyBound.identity)
  have ts:PolyBound t:=((PolyBound.constant A).mul ((us.add (PolyBound.constant 1)).pow e)).add qs
  have win:PolyBound (fun n=>windowSize (u n) (t n)):=(((PolyBound.constant 2).mul ts).add us).add (PolyBound.constant 1)
  have gs:PolyBound (fun n=>(c n).gates):=by
    apply ((PolyBound.constant 2).add (ts.mul ((step_polynomial D.q D.k 2).comp win))).dominated
    intro n
    exact tableau_price D.machine (V.source (Fields.word (ad n)) n) (t n)
  refine ⟨c,(PolyBound.identity.add qs).add gs,?_⟩
  intro a
  let n:=(s a).length
  let x:=Fields.word (ad n)
  let y:Fin n→Bool:=(s a).get
  have w:Fields.word (alt a)=ReductionLanguages.pair x y:=by
    have h:=ShortWitness.pair_data (ad n) y
    simpa only [y,List.ofFn_get] using h
  have out:g (ReductionLanguages.pair x y)=⟨q n,f a⟩:=by
    have h:=works a
    rw [w] at h
    exact h.trans (Fields.word_bits ⟨q n,f a⟩)
  funext j
  have h:=congrFun (tableau_value D.machine (V.source x n) (t n) y)
    (outPort D o (u n) (t n) (show q n≤t n by dsimp [t];omega) j)
  have hj:j.val<q n:=j.isLt
  have pos:position (-(t n:ℤ)) (⟨t n+j.val,by unfold windowSize;dsimp [t];omega⟩:Fin (windowSize (u n) (t n)))=(j.val:ℤ):=by simp [position]
  change _=(MultiTape.run D.machine (MultiTape.initial (V.source x n) y) (t n)).tape o
    (position (-(t n:ℤ)) ⟨t n+j.val,_⟩) 0 at h
  rw [V.initial,pos] at h
  exact h.trans (Uniform.clock_output D o g _ clk (ReductionLanguages.pair x y) (t n)
    (Nat.le_add_right ..) _ out j)

end Paper7.WordClass.Advice
#print axioms Paper7.WordClass.Advice.of_advice
