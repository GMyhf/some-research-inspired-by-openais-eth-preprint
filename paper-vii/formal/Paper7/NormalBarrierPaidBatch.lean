import Paper7.NormalBarrierPaidCollect
import Paper7.NormalBarrierPaidChoice

/-! All actual indexed calls, with independently proved representation
lengths and a genuine empty branch. The local time factor stays linear. -/
noncomputable section
namespace Paper7.NormalBarrier.Paid
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages MainUniform.SumDispatch
open NativeDfsActive.Storage NativeDfsLeaf
variable {α:Type} {src:α→Word} {gas:α→ℕ}
attribute [local irreducible] Prints Computes

theorem batch_short (n:α→ℕ) (f:(a:α)→Fin (n a)→Word) (cnt:Num src n)
    (short:Small (fun a:Item n=>(key src a).length) (fun a=>(f a.1 a.2).length)):
    Small (fun a=>(src a).length) (fun a=>(List.ofFn (f a)).flatten.length):=by
  obtain ⟨A,e,size⟩:=short
  let N:=fun a=>(src a).length
  have count_:Small N n:=(Small.same N).measured cnt
  have input_:Small N (fun a=>2*N a+n a+1):=
    (((Small.const N 2).mul (Small.same N)).add count_).add (Small.const N 1)
  apply (count_.mul (input_.polynomial A e)).of_le
  intro a
  have each (j:Fin (n a)):(f a j).length≤A*(2*N a+n a+1+1)^e:=by
    have key_:(key src (⟨a,j⟩:Item n)).length≤2*N a+n a+1:=by
      simp only [key,Product.pair_size,tally,List.length_replicate]
      change 2*N a+j.val+1≤2*N a+n a+1
      omega
    exact (size ⟨a,j⟩).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right key_ 1) e))
  simp only [List.length_flatten,List.map_ofFn,List.sum_ofFn]
  calc
    ∑j:Fin (n a),(f a j).length≤∑_j:Fin (n a),A*(2*N a+n a+1+1)^e:=Finset.sum_le_sum (fun j _=>each j)
    _=n a*(A*(2*N a+n a+1+1)^e):=by simp

theorem many (n:α→ℕ) (f:(a:α)→Fin (n a)→Word) (cnt:Num src n)
    (pos:∀a,0<n a) (fuel:∀a,0<gas a)
    (item:Paid (key src (n:=n)) (fun a=>f a.1 a.2) (gas∘Sigma.fst))
    (short:Small (fun a:Item n=>(key src a).length) (fun a=>(f a.1 a.2).length)):
    Paid src (fun a=>(List.ofFn (f a)).flatten) gas:=by
  let W:=fun a=>pair (src a) (tally (n a))
  obtain ⟨A,e,size⟩:=short
  let b:=fun a=>A*((W a).length+1)^e
  have small:Small (fun a=>(W a).length) b:=⟨A,e,fun _=>le_rfl⟩
  have each (a:α) (j:Fin (n a)):(f a j).length≤b a:=by
    have shorter:(key src (⟨a,j⟩:Item n)).length≤(W a).length:=by
      simp only [key,W,Product.pair_size,tally,List.length_replicate];omega
    exact (size ⟨a,j⟩).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right shorter 1) e))
  exact Paid.pre ((copy src).both cnt) (collect_le src n f b each small pos fuel item) fuel

theorem many_all (n:α→ℕ) (f:(a:α)→Fin (n a)→Word) (cnt:Num src n) (fuel:∀a,0<gas a)
    (item:Paid (key src (n:=n)) (fun a=>f a.1 a.2) (gas∘Sigma.fst))
    (short:Small (fun a:Item n=>(key src a).length) (fun a=>(f a.1 a.2).length)):
    Paid src (fun a=>(List.ofFn (f a)).flatten) gas:=by
  let L:={a:α//n a=0}
  let R:={a:α//0<n a}
  let l:L→α:=Subtype.val
  let r:R→α:=Subtype.val
  have empty_:Prints (src∘l) (fun a=>(List.ofFn (f (l a))).flatten):=by
    apply (constant (src∘l) []).congr
    intro a
    have eq_:(List.ofFn (f (l a)))=[]:=List.length_eq_zero_iff.mp (List.length_ofFn.trans a.property)
    rw [eq_];rfl
  let select:=fun a:Item (n∘r)=>(⟨r a.1,a.2⟩:Item n)
  have local_:=item.reindex select
  have nonempty:=many (n∘r) (fun a=>f (r a)) (cnt.reindex r) (fun a=>a.property)
    (fun a=>fuel (r a)) local_ (short.reindex select)
  have flag:=Capped.totalize (MainUniform.Numbers.lt_ (MainUniform.Numbers.const src 0) cnt.computes)
  apply partition (src:=src) (out:=fun a=>(List.ofFn (f a)).flatten) (gas:=gas)
    (fun a=>decide (0<n a)) flag l r fuel (from_prints empty_ (fun a=>fuel (l a))) nonempty
  intro a
  by_cases h:0<n a
  · exact Or.inr ⟨⟨a,h⟩,rfl,decide_eq_true h⟩
  · exact Or.inl ⟨⟨a,by omega⟩,rfl,decide_eq_false h⟩

end Paper7.NormalBarrier.Paid
#print axioms Paper7.NormalBarrier.Paid.many_all
#print axioms Paper7.NormalBarrier.Paid.batch_short
