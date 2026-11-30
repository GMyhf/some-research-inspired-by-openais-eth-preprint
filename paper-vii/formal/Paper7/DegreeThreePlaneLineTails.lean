import Paper7.DegreeThreePlaneTails
import Paper7.DegreeThreeWiring

/-! A nonempty run of actual XOR replacements retains the chosen two
geometric tails at each cut and exposes the four directed compulsory
crossbars of its last ladder. These four names are disjoint from all
transported edges. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.LineTails
open scoped Classical
variable {L:Type}
structure Result (W:Wired L) (ps:List (Wired.Pair L)) where
  extent:W.E↪(W.compile ps).E
  beam:Fin 4↪(W.compile ps).E
  separate:∀e i,extent e≠beam i
  exposed:∀(t:(W.compile ps).G.Tour) i,t.Uses (beam i)
  tail:∀z e,(W.compileEquiv ps z).Uses (extent e) ↔ z.val.Uses e

def side (W:Wired L) (p:Wired.Pair L) (a b:Bool) (e:W.E):Bool:=if e=W.signal p.val.1 then a else b

def run (W:Wired L) (a b:Bool) (p:Wired.Pair L):(ps:List (Wired.Pair L))→Result W (p::ps)
  | []=>by
    let s:=W.signal p.val.1;let t:=W.signal p.val.2
    have ne:s≠t:=fun eq=>p.property (W.signal.injective eq)
    refine {
      extent:=Tails.stepEmb s t (side W p a b)
      beam:=⟨fun i=>.inr (rung i),fun _ _ eq=>injective_rung (Sum.inr.inj eq)⟩
      separate:=Tails.separated s t _
      exposed:=compulsory W.G s t ne
      tail:=?_}
    intro z e
    exact Tails.truth W.G s t ne _ (W.unpack p [] z).val e
  | q::qs=>by
    let old:=run (W.step p) a b q qs
    let s:=W.signal p.val.1;let t:=W.signal p.val.2
    have ne:s≠t:=fun eq=>p.property (W.signal.injective eq)
    let carried:=Tails.stepEmb s t (side W p a b)
    refine {
      extent:=carried.trans old.extent
      beam:=old.beam
      separate:=fun e=>old.separate (carried e)
      exposed:=old.exposed
      tail:=?_}
    intro z e
    exact (old.tail (W.first p (q::qs) z) (carried e)).trans
      (Tails.truth W.G s t ne _ (W.unpack p (q::qs) z).val e)

def nonempty (W:Wired L) (a b:Bool) (ps:List (Wired.Pair L)) (ne:ps≠[]):Result W ps:=by
  cases ps with
  | nil=>exact (ne rfl).elim
  | cons p ps=>exact run W a b p ps
end Paper7.DegreeThreeHamiltonian.PlaneCross.LineTails
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.LineTails.nonempty
