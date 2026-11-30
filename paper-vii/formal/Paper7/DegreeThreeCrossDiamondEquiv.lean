import Paper7.DegreeThreeCrossDiamondContract
import Paper7.DegreeThreeWiring

/-! The doubled crossbar is a parsimonious bijection once its one
parallel-arc choice is specified. It preserves every older named
signal and exposes the two new arc flags as complementary signals. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross
open Equiv
open scoped Classical
namespace Diamond
variable {V E:Type} [Fintype V] [DecidableEq V] (G:Graph V E) (a:E)
abbrev Chosen:={t:G.Tour//t.Uses a}×Bool
def build (z:Chosen G a):=extend G a z.1.val z.1.property z.2

theorem injective:Function.Injective (build G a):=by
  rintro ⟨⟨p,hp⟩,b⟩ ⟨⟨q,hq⟩,c⟩ eq
  have same:p=q:=by
    apply Graph.Tour.ext;funext x
    have pnt:=congrArg (fun t:(graph G a).Tour=>decode a (t.edge (.inl x))) eq
    exact (decode_encode a (p.edge x)).symm.trans (pnt.trans (decode_encode a (q.edge x)))
  have bits:b=c:=by
    have h:((build G a (⟨p,hp⟩,b)).Uses (.inr 1))↔((build G a (⟨q,hq⟩,c)).Uses (.inr 1)):=eq ▸ Iff.rfl
    exact Bool.eq_iff_iff.mpr ((upper G a p hp b).symm.trans (h.trans (upper G a q hq c)))
  cases same;cases bits;rfl

theorem surjective:Function.Surjective (build G a):=by
  intro t;obtain ⟨p,live,cuts,same⟩:=path G a t
  exact ⟨(⟨recover G a t p live cuts same,kept_in G a t p live cuts same⟩,selected G a t),recovered G a t p live cuts same⟩
def equivalence:Chosen G a≃(graph G a).Tour:=Equiv.ofBijective _ ⟨injective G a,surjective G a⟩

theorem stored (z:Chosen G a) (e:E):(equivalence G a z).Uses (encode a e)↔z.1.val.Uses e:=by
  by_cases h:e=a
  · subst e
    have actual:(equivalence G a z).Uses (.inr 0):=by
      exact entry_edge G a _
    have named:encode a a=.inr 0:=dif_pos rfl
    rw [named];exact iff_of_true actual z.1.property
  · rw [encode,dif_neg h];exact residual G a z.1.val z.1.property z.2 ⟨e,h⟩

def storedSignal (a:E):E⊕Bool→Edges a:=Sum.elim (encode a) (fun b=>.inr (arc b))
theorem stored_injective (a:E):Function.Injective (storedSignal a):=by
  rintro (e|b) (f|c) eq
  · apply congrArg Sum.inl
    have h:=congrArg (decode a) eq
    exact (decode_encode a e).symm.trans (h.trans (decode_encode a f))
  · change encode a e=Sum.inr (arc c) at eq
    by_cases h:e=a <;>cases c <;>simp [encode,h,arc] at eq
  · change Sum.inr (arc b)=encode a f at eq
    by_cases h:f=a <;>cases b <;>simp [encode,h,arc] at eq
  · change Sum.inr (α:=Kept a) (arc b)=Sum.inr (arc c) at eq
    have h:=Sum.inr.inj eq
    cases b <;>cases c <;>simp [arc] at h ⊢
end Diamond

namespace DiamondWiring
variable {L:Type}
def split (W:Wired L) (i:L):Wired (L⊕Bool) where
  V:=W.V⊕Fin 2
  E:=Diamond.Edges (W.signal i)
  vertexType:=inferInstance
  edgeType:=inferInstance
  G:=Diamond.graph W.G (W.signal i)
  signal:=⟨Diamond.storedSignal (W.signal i)∘Sum.map W.signal id,
    (Diamond.stored_injective _).comp (Sum.map_injective.mpr ⟨W.signal.injective,Function.injective_id⟩)⟩
def choices (W:Wired L) (i:L) (forced:∀t:W.G.Tour,t.Uses (W.signal i)):
    (W.G.Tour×Bool)≃(split W i).G.Tour:=
  ((⟨fun t=>⟨t,forced t⟩,Subtype.val,fun _=>rfl,fun _=>rfl⟩:W.G.Tour≃{t:W.G.Tour//t.Uses (W.signal i)}).prodCongr
    (Equiv.refl Bool)).trans (Diamond.equivalence W.G (W.signal i))
theorem kept (W:Wired L) (i:L) (forced:∀t:W.G.Tour,t.Uses (W.signal i))
    (z:W.G.Tour×Bool) (l:L):((choices W i forced) z).Uses ((split W i).signal (.inl l)) ↔ z.1.Uses (W.signal l):=
  Diamond.stored W.G (W.signal i) (⟨z.1,forced z.1⟩,z.2) (W.signal l)
theorem flags (W:Wired L) (i:L) (forced:∀t:W.G.Tour,t.Uses (W.signal i))
    (z:W.G.Tour×Bool) (b:Bool):((choices W i forced) z).Uses ((split W i).signal (.inr b)) ↔ z.2=b:=by
  cases b with
  | false=>exact Diamond.lower W.G (W.signal i) z.1 (forced z.1) z.2
  | true=>exact Diamond.upper W.G (W.signal i) z.1 (forced z.1) z.2
end DiamondWiring
end Paper7.DegreeThreeHamiltonian.PlaneCross
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Diamond.equivalence
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.DiamondWiring.choices
