import Paper7.NormalBarrierTimedChoice
import Paper7.WordClassPhysicalLists

/-! Collect all actual indexed outputs, including the zero-length case.
An empty list executes a direct empty writer and invokes no item machine. -/
noncomputable section
namespace Paper7.DensePacketRing.Timed
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages MainUniform.SumDispatch
variable {α : Type} {src : α→Word} {gas : α→ℕ}

theorem many_all (n : α→ℕ) (f : (a:α)→Fin (n a)→Word) (cnt : Num src n) (fuel : ∀a,0<gas a)
    (item : Timed (key src (n:=n)) (fun a=>f a.1 a.2) (gas∘Sigma.fst)) :
    Timed src (fun a=>(List.ofFn (f a)).flatten) gas := by
  let L:={a:α//n a=0}
  let R:={a:α//0<n a}
  let l:L→α:=Subtype.val
  let r:R→α:=Subtype.val
  have empty_:Prints (src∘l) (fun a=>(List.ofFn (f (l a))).flatten):=by
    apply (constant (src∘l) []).congr
    intro a
    have eq_:(List.ofFn (f (l a)))=[]:=List.length_eq_zero_iff.mp (List.length_ofFn.trans a.property)
    rw [eq_];rfl
  have local_:=item.reindex (fun a:MainUniform.SumDispatch.Item (n∘r)=>⟨r a.1,a.2⟩)
  have nonempty:=many (n∘r) (fun a=>f (r a)) (cnt.reindex r).computes (fun a=>a.property)
    (fun a=>fuel (r a)) local_
  have flag:=Capped.totalize (MainUniform.Numbers.lt_ (MainUniform.Numbers.const src 0) cnt.computes)
  apply partition (src:=src) (out:=fun a=>(List.ofFn (f a)).flatten) (gas:=gas) (fun a=>decide (0<n a)) flag l r fuel (from_prints empty_ (fun a=>fuel (l a))) nonempty
  intro a
  by_cases h:0<n a
  · exact Or.inr ⟨⟨a,h⟩,rfl,decide_eq_true h⟩
  · exact Or.inl ⟨⟨a,by omega⟩,rfl,decide_eq_false h⟩

end Paper7.DensePacketRing.Timed
#print axioms Paper7.DensePacketRing.Timed.many_all
