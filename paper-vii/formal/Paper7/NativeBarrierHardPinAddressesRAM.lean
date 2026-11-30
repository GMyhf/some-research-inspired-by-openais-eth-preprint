import Paper7.NativeBarrierHardPinSize
import Paper7.NativeBarrierHardPinRAM
namespace Paper7.NativeHardPins.Sparse
open scoped BigOperators
/-- Degrees are known from the first sequential scan. Each variable now
gets one contiguous slice in the inverse occurrence array. -/
structure Offsets (V:Type) where
  start:V→ℕ
  total:ℕ
  ops:ℕ
def offsets [DecidableEq V] (d:V→ℕ):List V→Offsets V
  | []=>⟨fun _=>0,0,1⟩
  | v::vs=>let b:=offsets d vs;⟨fun u=>if u=v then b.total else b.start u,b.total+d v,b.ops+5⟩

theorem offset_sum [DecidableEq V] (d:V→ℕ) (vs:List V):
    (offsets d vs).total=(vs.map d).sum ∧ (offsets d vs).ops=5*vs.length+1:=by
  induction vs with|nil=>simp [offsets]|cons v vs ih=>simp [offsets,ih.1,ih.2];omega

theorem span [DecidableEq V] (d:V→ℕ) (vs:List V) (v:V) (m:v∈vs):
    (offsets d vs).start v+d v≤(offsets d vs).total:=by
  induction vs with
  | nil=>simp at m
  | cons a vs ih=>
    by_cases h:v=a
    · subst a;simp [offsets]
    · have e:=ih ((List.mem_cons.mp m).resolve_left h);simp [offsets,h];omega

theorem separate [DecidableEq V] (d:V→ℕ) (vs:List V) (u v:V) (old_:u∈vs) (new_:v∈vs) (ne:u≠v)
    (i:Fin (d u)) (j:Fin (d v)):(offsets d vs).start u+i.val≠(offsets d vs).start v+j.val:=by
  induction vs with
  | nil=>simp at old_
  | cons a vs ih=>
    by_cases l:u=a
    · subst a;have r:v≠u:=Ne.symm ne;have z:=span d vs v ((List.mem_cons.mp new_).resolve_left r);simp [offsets,r];omega
    by_cases r:v=a
    · subst a;have z:=span d vs u ((List.mem_cons.mp old_).resolve_left ne);simp [offsets,ne];omega
    · simp [offsets,l,r];exact ih ((List.mem_cons.mp old_).resolve_left l) ((List.mem_cons.mp new_).resolve_left r)

structure IndexWord where
  wire:ℕ
  interior:Bool
  ordinal:ℕ
  side:Bool
  deriving DecidableEq
def name {F:DefinitionalCNF.CNF (CircuitEncoding.Wire (Fin w) g)} (P:Ports F):(Edge P×Bool)→IndexWord
  | (⟨v,.inl i⟩,b)=>⟨RAM.address v,false,i.val,b⟩
  | (⟨v,.inr i⟩,b)=>⟨RAM.address v,true,i.val,b⟩

theorem separate_name {F:DefinitionalCNF.CNF (CircuitEncoding.Wire (Fin w) g)} (P:Ports F):
    Function.Injective (name P):=by
  rintro ⟨⟨u,i⟩,b⟩ ⟨⟨v,j⟩,c⟩ eq
  have h:RAM.address u=RAM.address v:=by cases i <;>cases j <;>exact congrArg IndexWord.wire eq
  obtain rfl:=RAM.injective h
  cases i <;>cases j <;>simp [name] at eq ⊢ <;>exact ⟨Fin.ext eq.1,eq.2⟩

theorem named_bounds (c:CircuitEncoding.Circuit (Fin w)) (ps:Pins w) (e:Edge (indexed (formula c ps))×Bool):
    (name _ e).wire<records c ∧ (name _ e).ordinal<12*records c:=by
  let F:=formula c ps;let P:=indexed F
  obtain ⟨⟨v,i⟩,b⟩:=e
  have mass: P.degree v≤∑u,P.degree u:=Finset.single_le_sum (fun u _=>Nat.zero_le (P.degree u)) (Finset.mem_univ v)
  rw [degree_sum] at mass
  have H:Sparse.size F≤12*records c:=(linear c ps).2.1
  have first:RAM.address v<records c:=by have h:=RAM.before v;unfold records;omega
  have bound:(indexed (formula c ps)).degree v≤12*records c:=mass.trans H
  cases i with
  | inl i=>exact ⟨first,by have h:=i.isLt;change i.val<_;omega⟩
  | inr i=>exact ⟨first,by have h:=i.isLt;change i.val<_;omega⟩

end Paper7.NativeHardPins.Sparse
#print axioms Paper7.NativeHardPins.Sparse.separate
#print axioms Paper7.NativeHardPins.Sparse.named_bounds

