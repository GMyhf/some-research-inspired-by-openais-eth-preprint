import Paper7.DNNFExplicitNativeCarrier
import Paper7.FinitePrecisionOrdinaryMenu

/-! In this very ordered ordinary formula the old variable, signed
unit and binary-OR row tables use the concrete occurrence indices.
Equality subdivision has one freely chosen spin per occurrence. -/
namespace Paper7.DNNF.Explicit.NativeLayout
open PinnedFile OrdinaryMenu SourceHost NativeNetwork Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable (N:ℕ) [NeZero N]
abbrev Port (v:Site N):={q:Wire N×Bool // owner N q=v}
def varPin (i:Variable N):Port N (.inl i):=⟨(.inl i,false),rfl⟩
def unitPin (i:Variable N):Port N (.inr (.inl i)):=⟨(.inl i,true),rfl⟩
def edgePin (i:Arc N) (s:Bool):Port N (.inr (.inr i)):=⟨(.inr (i,s),true),rfl⟩
def relation (s:Variable N→Bool):(v:Site N)→(Port N v→Bool)→Prop
  | .inl i,y=>∀q,y q=y (varPin N i)
  | .inr (.inl i),y=>y (unitPin N i)=s i
  | .inr (.inr i),y=>y (edgePin N i false)=true ∨ y (edgePin N i true)=true
noncomputable def tensors (R:Type) [Zero R] [One R] (s:Variable N→Bool):Tensors (owner N) R:=
  fun v y=>if relation N s v y then 1 else 0
def assignment (s:Variable N→Bool):Wire N→Bool:=s ∘ variableAt N
theorem parent {v:Variable N} (p:Port N (.inl v)):variableAt N p.val.1=v:=by
  obtain ⟨⟨w,b⟩,h⟩:=p;cases b with
  | false=>exact Sum.inl.inj h
  | true=>exact Sum.noConfusion h

theorem all_rows (s:Variable N→Bool) (y:Wire N→Bool):
    (∀v,relation N s v (fun p=>y p.val.1)) ↔ y=assignment N s ∧ (graph N).pos (s ∘ name N):=by
  constructor
  · intro h
    have same:y=assignment N s:=by
      funext w
      have a:=h (.inl (variableAt N w)) (⟨(w,false),rfl⟩:Port N (.inl (variableAt N w)))
      exact a.trans (h (.inr (.inl (variableAt N w))))
    refine ⟨same,(edges N s).mp ?_⟩
    subst y;intro e;exact h (.inr (.inr e))
  · rintro ⟨rfl,h⟩ (v|i|e)
    · intro p;exact congrArg s (parent N p)
    · rfl
    · exact (edges N s).mpr h e

theorem private_site {R:Type} [Zero R] [One R] (s t:Variable N→Bool) (i:Variable N)
    (other:∀v,v≠i→s v=t v) (v:Site N) (away:v≠.inr (.inl i)):
    tensors N R s v=tensors N R t v:=by
  rcases v with j|j|e
  · rfl
  · have h:j≠i:=fun eq=>away (eq ▸ rfl)
    funext bits;by_cases bit:bits (unitPin N j)=t j <;>simp [tensors,relation,other j h,bit]
  · rfl

theorem root (R:Type) [CommRing R] (s:Variable N→Bool):
    contraction (subdivide (owner N) (tensors N R s))=if (graph N).pos (s ∘ name N) then 1 else 0:=by
  classical
  rw [subdivision,SourceHost.original]
  have factors (y:Wire N→Bool): (∏v:Site N,tensors N R s v (fun p=>y p.val.1))=
      if y=assignment N s ∧ (graph N).pos (s ∘ name N) then 1 else 0:=by
    by_cases h:∀v,relation N s v (fun p=>y p.val.1)
    · rw [if_pos ((all_rows N s y).mp h)];simp [tensors,h]
    · obtain ⟨v,bad⟩:=not_forall.mp h
      rw [if_neg (fun z=>h ((all_rows N s y).mpr z))]
      exact prod_eq_zero (mem_univ v) (if_neg bad)
  simp only [factors]
  by_cases h:(graph N).pos (s ∘ name N) <;>simp [h]

end Paper7.DNNF.Explicit.NativeLayout
#print axioms Paper7.DNNF.Explicit.NativeLayout.private_site
#print axioms Paper7.DNNF.Explicit.NativeLayout.root
