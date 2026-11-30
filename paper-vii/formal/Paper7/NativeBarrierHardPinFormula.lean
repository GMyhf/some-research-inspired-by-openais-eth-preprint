import Paper7.NativeBarrierHardPinTidy
import Paper7.MainCNFFactors

namespace Paper7.NativeHardPins
open CircuitEncoding SharedCircuit DefinitionalCNF
open scoped BigOperators

abbrev Pins (w:ℕ):=Fin w→Option Bool
def units (pins:Pins w) (g:ℕ):CNF (Wire (Fin w) g):=(List.finRange w).filterMap fun i=>(pins i).map fun b=>[(.inl i,b)]
def formula (c:Circuit (Fin w)) (pins:Pins w):CNF (Wire (Fin w) c.gates):=units pins c.gates++(show CNF (Wire (Fin w) c.gates) from CircuitEncoding.formula (cleaned c))
def Agrees (pins:Pins w) (x:Fin w→Bool):Prop:=∀i b,pins i=some b→x i=b
def free (pins:Pins w):Finset (Fin w):=Finset.univ.filter fun i=>(pins i).isNone
def fill (pins:Pins w) (a:↥(free pins)→Bool) (i:Fin w):Bool:=
  if h:i∈free pins then a ⟨i,h⟩ else (pins i).getD false
theorem fill_fixed (pins:Pins w) (a:↥(free pins)→Bool):Agrees pins (fill pins a):=by
  intro i b eq;have h:i∉free pins:=by simp [free,eq]
  simp [fill,h,eq]
theorem fill_free (pins:Pins w) (a:↥(free pins)→Bool) (i:↥(free pins)):fill pins a i=a i:=by
  simp [fill,i.property]
theorem fill_original (pins:Pins w) (x:Fin w→Bool) (ok:Agrees pins x):fill pins (fun i=>x i.val)=x:=by
  funext i;cases h:pins i with
  | none=>have z:i∈free pins:=by simp [free,h]
          simp [fill,z]
  | some b=>exact (fill_fixed pins _ i b h).trans (ok i b h).symm

theorem literal_iff (x:V→Bool) (i:V) (b:Bool):clauseValue x [(i,b)]=true ↔ x i=b:=by
  cases h:x i <;>cases b <;>simp [clauseValue,literalValue,h]

theorem units_exact (pins:Pins w) (z:Wire (Fin w) g→Bool):Holds (units pins g) z ↔ Agrees pins (z∘Sum.inl):=by
  constructor
  · intro all i b hit;apply (literal_iff z (.inl i) b).mp
    exact all _ (List.mem_filterMap.mpr ⟨i,List.mem_finRange _,by simp [hit]⟩)
  · intro ok C mem;obtain ⟨i,_,loc⟩:=List.mem_filterMap.mp mem
    cases eq:pins i with
    | none=>simp [eq] at loc
    | some b=>simp [eq] at loc;subst C;exact (literal_iff z (.inl i) b).mpr (ok i b eq)

theorem holds (c:Circuit (Fin w)) (pins:Pins w) (x:Fin w→Bool) (z:Fin c.gates→Bool):
    Holds (formula c pins) (Sum.elim x z) ↔ Agrees pins x ∧ z=c.table.run (Op.value x) ∧ c.eval x=true:=by
  rw [formula,holds_append,units_exact,CircuitEncoding.satisfies,clean_eval];change Agrees pins x ∧ z=(clean c.table).run (Op.value x) ∧ _ ↔ _;rw [clean_run]

def modelsEquiv (c:Circuit (Fin w)) (pins:Pins w):
    {v:Wire (Fin w) c.gates→Bool // Holds (formula c pins) v} ≃ {a:↥(free pins)→Bool // c.eval (fill pins a)=true} where
  toFun z:=by
    let x:=z.val∘Sum.inl;let y:=z.val∘Sum.inr
    have joint:Sum.elim x y=z.val:=by funext q;cases q <;>rfl
    have h:=(holds c pins x y).mp (joint.symm ▸ z.property)
    exact ⟨fun i=>x i.val,by rw [fill_original pins x h.1];exact h.2.2⟩
  invFun a:=let x:=fill pins a.val;⟨Sum.elim x (c.table.run (Op.value x)),(holds c pins x _).mpr ⟨fill_fixed pins a.val,rfl,a.property⟩⟩
  left_inv z:=by
    let x:=z.val∘Sum.inl;let y:=z.val∘Sum.inr
    have joint:Sum.elim x y=z.val:=by funext q;cases q <;>rfl
    have h:=(holds c pins x y).mp (joint.symm ▸ z.property)
    apply Subtype.ext;change Sum.elim (fill pins (fun i=>x i.val)) (c.table.run (Op.value (fill pins (fun i=>x i.val))))=z.val
    rw [fill_original pins x h.1,←h.2.1];exact joint
  right_inv a:=by apply Subtype.ext;funext j;exact fill_free pins a.val j

def count (c:Circuit (Fin w)) (pins:Pins w):ℕ:=∑a:↥(free pins)→Bool,(c.eval (fill pins a)).toNat

theorem exact (c:Circuit (Fin w)) (pins:Pins w):
    Fintype.card {v:Wire (Fin w) c.gates→Bool // Holds (formula c pins) v}=count c pins:=by
  rw [Fintype.card_congr (modelsEquiv c pins),Fintype.card_subtype,Finset.card_filter,count]
  apply Finset.sum_congr rfl;intro a _;cases c.eval (fill pins a) <;>rfl

theorem pinned_count (c:Circuit (Fin w)) (x:Fin w→Bool):count c (fun i=>some (x i))=(c.eval x).toNat:=by
  let ps:Pins w:=fun i=>some (x i)
  have empty:free ps=∅:=by ext i;simp [free,ps]
  have size:Fintype.card (↥(free ps)→Bool)=1:=by simp [empty]
  have same (a:↥(free ps)→Bool):fill ps a=x:=by funext i;exact fill_fixed ps a i (x i) rfl
  change (∑a:↥(free ps)→Bool,(c.eval (fill ps a)).toNat)=_
  simp only [same,Finset.sum_const,Finset.card_univ,size,one_smul]

end Paper7.NativeHardPins
#print axioms Paper7.NativeHardPins.modelsEquiv
#print axioms Paper7.NativeHardPins.pinned_count

