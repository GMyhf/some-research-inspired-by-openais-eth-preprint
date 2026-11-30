import Paper7.AlgebraPermissionFixedInterpreter
import Paper7.NormalBarrierCircuitDegree
import Paper7.AlgebraPermissionUniversalSize
import Paper7.AlgebraPermissionDiagonalOrder

/-! Clone the single fixed interpreter first, then attach one unary
literal to each public root. The ordered variable names, all degrees,
and all clause lengths are independent of the private signs. -/
namespace Paper7.PermissionFixedFormula
open SharedCircuit TruthComposition DefinitionalCNF CNFCloning PermissionFixedInterpreter
open scoped BigOperators Classical
noncomputable section
def publicSize (a w:ℕ):=(a+w+1)*UniversalCodec.width (a+w)+a
def order (a w:ℕ):Public a w≃Fin (publicSize a w):=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv
abbrev base (a w:ℕ):=TruthCNF.withOutput (circuit a w).body (circuit a w).output
abbrev Site (a w:ℕ):=Clone (base a w)
def slot (a w:ℕ) (i:Fin (publicSize a w)):Site a w:=root (base a w) (.inl (.inl ((order a w).symm i)))
def signs (a w:ℕ) (z:Public a w→Bool):CNF (Site a w):=
  List.ofFn (fun i:Fin (publicSize a w)=>[(slot a w i,z ((order a w).symm i))])
def core (a w:ℕ) (z:Public a w→Bool):CNF (Site a w):=encode (base a w)++signs a w z

variable (a w:ℕ) (z:Public a w→Bool)
theorem locks (y:Site a w→Bool): Holds (signs a w z) y ↔ (fun j:Public a w=>y (root (base a w) (.inl (.inl j))))=z:=by
  have one (i:Fin (publicSize a w)):clauseValue y [(slot a w i,z ((order a w).symm i))]=true ↔
      y (slot a w i)=z ((order a w).symm i):=by cases z ((order a w).symm i) <;> simp [clauseValue,literalValue]
  constructor
  · intro h;funext j
    have r:=(one ((order a w) j)).mp (h _ (List.mem_ofFn.mpr ⟨(order a w) j,rfl⟩))
    simpa only [slot,Equiv.symm_apply_apply] using r
  · intro eq q hq;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hq
    exact (one i).mpr (congrFun eq _)

def models:{y // Holds (core a w z) y} ≃ {x // Holds (file a w z) x} where
  toFun y:=⟨fun v=>y.val (root (base a w) v),by
    obtain ⟨hc,hp⟩:=(holds_append _ _ y.val).mp y.property
    rw [file,TruthPartialPins.formula,holds_append,TruthPartialPins.pin_value]
    exact ⟨((encode_characterization _ _).mp hc).2,(locks a w z _).mp hp⟩⟩
  invFun x:=⟨fun c=>x.val c.1,by
    obtain ⟨hc,hp⟩:=(holds_append (base a w) (TruthPartialPins.pins (circuit a w).length z) x.val).mp x.property
    apply (holds_append _ _ _).mpr
    exact ⟨(encode_characterization _ _).mpr ⟨rfl,hc⟩,(locks a w z _).mpr ((TruthPartialPins.pin_value _ _ _).mp hp)⟩⟩
  left_inv y:=Subtype.ext ((encode_characterization _ _).mp ((holds_append _ _ y.val).mp y.property).1).1.symm
  right_inv _:=rfl

theorem count_ (p:Program (BoolGate (Fin (a+w))) (a+w)) (o:Fin (a+w)) (x:Fin a→Bool):
    Nat.card {y // Holds (core a w (pins p o x)) y}=Nat.card {y:Fin w→Bool // accepted p o x y=true}:=
  (Nat.card_congr (models a w _)).trans (exact_count p o x)

theorem names (z':Public a w→Bool):shape (core a w z)=shape (core a w z'):=by
  simp only [shape,core,List.map_append,signs,List.map_ofFn,Function.comp_def,List.map_cons,List.map_nil]
theorem lengths (z':Public a w→Bool):(core a w z).map List.length=(core a w z').map List.length:=by
  simp only [core,List.map_append,signs,List.map_ofFn,Function.comp_def,List.length_cons,List.length_nil]
theorem width_three_ :∀c∈core a w z,c.length≤3:=by
  intro c hc;rcases List.mem_append.mp hc with h|h
  · exact encode_width _ (TruthCNF.output_size (circuit a w).body (circuit a w).output).2 c h
  · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h;change 1≤3;decide

theorem injective :Function.Injective (slot a w):=by
  intro i j h;exact (order a w).symm.injective (Sum.inl.inj (Sum.inl.inj (congrArg Sigma.fst h)))

theorem degree (v:Site a w): occurrences (core a w z) v≤3:=by
  classical
  rw [core,occurrences_append]
  have eq:occurrences (signs a w z) v=∑i:Fin (publicSize a w), if slot a w i=v then 1 else 0:=by
    simp [occurrences,signs,List.countP_flatten,List.map_ofFn,List.sum_ofFn]
  rw [eq]
  by_cases member:∃i,slot a w i=v
  · obtain ⟨i,rfl⟩:=member
    have cnt:=NormalBarrier.CircuitOrdinary.root_in_clone (base a w) (.inl (.inl ((order a w).symm i)))
    change occurrences (encode (base a w)) (slot a w i)=2 at cnt
    simp [cnt,(injective a w).eq_iff]
  · have ne (i):slot a w i≠v:=fun e=>member ⟨i,e⟩
    simpa only [ne,if_false,Finset.sum_const_zero,Nat.add_zero] using occurrence_three (base a w) v

theorem used:Function.Surjective (owner (core a w z)):=by
  classical
  intro v
  obtain ⟨i,hi⟩:=PermissionUniversalSize.positive_occ (base a w) v
  have old_:0<Fintype.card (Fiber (encode (base a w)) v):=Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩
  rw [NormalBarrier.CircuitOrdinary.occurrences_card] at old_
  have pos:0<Fintype.card (Fiber (core a w z) v):=by
    rw [NormalBarrier.CircuitOrdinary.occurrences_card,core,occurrences_append]
    omega
  obtain ⟨j⟩:=Fintype.card_pos_iff.mp pos
  exact ⟨j.val,j.property⟩

#print axioms models
#print axioms degree
#print axioms used
end
end Paper7.PermissionFixedFormula
