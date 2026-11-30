import Paper7.WilliamsTableauLocalQuery

noncomputable section
namespace Paper7.WilliamsTableau
open WilliamsHierarchy CircuitEncoding
namespace Instance
def history (I:Instance) (p:Program):History p I.d I.T:=decodeTable I.time_room (I.witness p)
theorem advance (I:Instance) (i:Fin I.T) (z:Cell I.d):
    (Location.mk I (instant I.time_room i.castSucc) z).nextT=instant I.time_room i.succ:=by
  apply Fin.ext;change (i.val+1)%2^I.h=i.val+1
  exact Nat.mod_eq_of_lt ((Nat.succ_le_of_lt i.isLt).trans_lt I.time_room)
theorem pointwise (I:Instance) (p:Program):
    (∀t:Cell I.h,∀z:Cell I.d,Location.good p ⟨I,t,z⟩) ↔ Valid (CircuitLanguages.Fields.word I.x) (I.history p):=by
  constructor
  · intro go
    refine ⟨fun z=>(go (instant I.time_room 0) z).1 rfl,fun i z=>(go (instant I.time_room i) z).2.1 (Nat.le_of_lt_succ i.isLt),?_,?_⟩
    · intro t z;have e:=(go (instant I.time_room t.castSucc) z).2.2.1 t.isLt
      rw [I.advance t z] at e;exact e
    · exact (go (instant I.time_room (Fin.last I.T)) (positive0 I.d)).2.2.2 rfl
  · rintro ⟨start,reads,steps,fin⟩ t z
    have same (i:Fin (I.T+1)) (e:i.val=t.val):instant I.time_room i=t:=Fin.ext e
    refine ⟨fun at0=>?_,fun in_=>?_,fun before=>?_,fun last=>?_⟩
    · rw [←same 0 at0.symm];exact start z
    · let i:Fin (I.T+1):=⟨t.val,Nat.lt_succ_of_le in_⟩;rw [←same i rfl];exact reads i z
    · let i:Fin I.T:=⟨t.val,before⟩
      rw [←same i.castSucc rfl,I.advance i z];exact steps i z
    · rw [←same (Fin.last I.T) last.symm];exact fin

def digitCell {w:ℕ} (f:Fin w→Bool):Cell w:=⟨FiniteThreshold.number f,FiniteThreshold.number_lt f⟩
theorem digitBits {w:ℕ} (f:Fin w→Bool):bits (digitCell f)=f:=
  FiniteThreshold.number_injective _ (FiniteThreshold.number_digits w _ (FiniteThreshold.number_lt f))
def atAddress (I:Instance) (y:Fin (I.h+I.d)→Bool):Location:=
  ⟨I,digitCell (fun j=>y (Fin.castAdd I.d j)),digitCell (fun j=>y (Fin.natAdd I.h j))⟩
theorem address_bits (I:Instance) (y:Fin (I.h+I.d)→Bool):(I.atAddress y).args=y:=by
  change Fin.append (bits (digitCell _)) (bits (digitCell _))=y
  rw [digitBits,digitBits];funext i;refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · rw [Fin.append_left]
  · rw [Fin.append_right]
theorem all_addresses (I:Instance) (p:Program):
    (∀y:Fin (I.h+I.d)→Bool,Location.good p (I.atAddress y)) ↔ Valid (CircuitLanguages.Fields.word I.x) (I.history p):=by
  rw [←I.pointwise p];constructor
  · intro H t z;let q:Location:=⟨I,t,z⟩
    have recover:I.atAddress q.args=q:=by
      have et:digitCell (fun j=>q.args (Fin.castAdd I.d j))=t:=by apply bits_inj;rw [digitBits];funext j;exact Fin.append_left ..
      have ez:digitCell (fun j=>q.args (Fin.natAdd I.h j))=z:=by apply bits_inj;rw [digitBits];funext j;exact Fin.append_right ..
      change Location.mk I _ _=q;rw [et,ez]
    have g:=H q.args;rw [recover] at g;exact g
  · exact fun H y=>H _ _
theorem sound (I:Instance) (p:Program) (h:∀y:Fin (I.h+I.d)→Bool,Location.good p (I.atAddress y)):
    p.acceptsWithin (CircuitLanguages.Fields.word I.x) I.T:=
  (exact p _ I.d I.T I.area).mp ⟨_,(I.all_addresses p).mp h⟩
end Instance
end Paper7.WilliamsTableau
#print axioms Paper7.WilliamsTableau.Instance.sound
