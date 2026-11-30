import Paper7.PermissionFixedSyntax

/-! Read exactly the opcode-bank cells for legal constants, input numbers,
and pairs of strict predecessors. The final field must name a real gate. -/
namespace Paper7.PermissionFixedSyntaxScan
open SharedCircuit UniversalCodec PermissionBareRecordRelation PermissionFixedOpcodeTable PermissionFixedGateStep PermissionFixedSyntax
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter
def row (S K A:Term d):Rel d:=
  .or (.read A) (.or (.read (A.plus (.constant 1)))
    (.or (.ex S (.read (PermissionFixedGateRelation.arg S A)))
      (.ex K (.ex K.up (.read (PermissionFixedGateRelation.codeAt S A))))))
def valid_ (S B:Term d):Rel d:=
  .and (.not (.ex S (.not (row S.up index (tag S.up B.up index))))) (.ex S (.read ((tag S B S).up.plus index)))
theorem row_ok (S K A:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (cap z:ℕ) (small:K.eval v≤S.eval v)
    (room:A.eval v+size (S.eval v)≤cap) (flags:∀c<size (S.eval v),m (A.eval v+c:ℕ)=decide (z=c)):
    (row S K A).holds v m cap↔∃g:Code (S.eval v) (K.eval v),z=number g:=by
  let s:=S.eval v;let k:=K.eval v;let a:=A.eval v
  have bound (g:Code s k):number g<size s:=by simpa only [size,pow_two] using number_bound small g
  have hit (c:ℕ) (h:c<size s):a+c<cap ∧ m (a+c:ℕ)=true ↔ z=c:=by
    rw [flags _ h,decide_eq_true_eq];exact and_iff_right (by change a+size s≤cap at room;omega)
  have zero_:a<cap ∧ m a=true ↔ z=0:=by simpa only [Nat.add_zero] using hit 0 (bound (.inl false))
  have one_:=(hit 1 (bound (.inl true)))
  have input (i:ℕ) (hi:i<s):((Rel.read (PermissionFixedGateRelation.arg S A)).holds (extend v i) m cap) ↔ z=2+i:=by
    change _<cap ∧ m _=true↔_
    simpa only [PermissionFixedGateRelation.arg,Term.plus,Term.eval,Bin.eval,Term.lifted,index_value]
      using hit (2+i) (bound (.inr (.inl ⟨i,hi⟩)))
  have pair (i j:ℕ) (hi:i<k) (hj:j<k):
      (Rel.read (PermissionFixedGateRelation.codeAt S A)).holds (extend (extend v i) j) m cap ↔ z=2+s+i*s+j:=by
    change _<cap ∧ m _=true↔_
    simpa only [PermissionFixedGateRelation.codeAt,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,index_value,
      a,s,Nat.add_assoc] using hit (2+s+i*s+j) (bound (.inr (.inr (⟨i,hi⟩,⟨j,hj⟩))))
  change (a<cap ∧ m a=true ∨ a+1<cap ∧ m (a+1:ℕ)=true ∨ (∃i<s,_) ∨ ∃i<k,∃j<K.up.eval (extend v i),_)↔_
  rw [zero_,one_];simp only [Term.lifted]
  constructor
  · rintro (h|h|⟨i,hi,h⟩|⟨i,hi,j,hj,h⟩)
    · exact ⟨.inl false,h⟩
    · exact ⟨.inl true,h⟩
    · exact ⟨.inr (.inl ⟨i,hi⟩),(input i hi).mp h⟩
    · exact ⟨.inr (.inr (⟨i,hi⟩,⟨j,hj⟩)),(pair i j hi hj).mp h⟩
  · rintro ⟨b|(i|⟨i,j⟩),h⟩
    · cases b <;>simp_all [number]
    · exact Or.inr (Or.inr (Or.inl ⟨i.val,i.isLt,(input i.val i.isLt).mpr h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i.val,i.isLt,j.val,j.isLt,(pair i.val j.val i.isLt j.isLt).mpr h⟩))
theorem original (S B:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (cap:ℕ) (desc:Desc (S.eval v))
    (room:R (S.eval v) (B.eval v)≤cap)
    (flags:∀i:Fin (S.eval v+1),∀z<size (S.eval v),m (start (S.eval v) (B.eval v)+i.val*size (S.eval v)+z:ℕ)=decide (FiniteThreshold.number (desc i)=z)):
    (valid_ S B).holds v m cap↔Legal desc:=by
  let s:=S.eval v;let b:=B.eval v;let a:=start s b;let Q:=size s
  have sub (i:Fin (s+1)):a+i.val*Q+Q≤cap:=by
    have p:=Nat.mul_le_mul_right Q i.isLt;rw [Nat.succ_mul] at p;change a+(s+1)*Q≤cap at room;omega
  have check (i:Fin s):(row S.up index (tag S.up B.up index)).holds (extend v i.val) m cap↔Row desc i:=by
    let w:=extend v i.val;have site:(tag S.up B.up index).eval w=a+i.val*Q:=by rw [(terms S.up B.up index w).2.2.1,Term.lifted,Term.lifted,index_value]
    have z:=row_ok S.up index (tag S.up B.up index) w m cap (FiniteThreshold.number (desc i.castSucc))
      (by rw [index_value,Term.lifted];exact i.isLt.le) (by rw [site,Term.lifted];exact sub i.castSucc)
      (by intro c hc;rw [site];apply flags i.castSucc;rwa [Term.lifted] at hc)
    have align {a a' b b' num:ℕ} (l:a=a') (r:b=b') : (∃g:Code a b,num=number g) ↔ (∃g:Code a' b',num=number g):=by subst a';subst b';rfl
    exact z.trans (align (Term.lifted S v i.val) (index_value ..))
  have out (i:Fin s):((Rel.read ((tag S B S).up.plus index)).holds (extend v i.val) m cap) ↔ FiniteThreshold.number (desc (Fin.last s))=i.val:=by
    change _<cap ∧ m _=true ↔ _
    have z:((tag S B S).up.plus index).eval (extend v i.val)=a+s*Q+i.val:=by change (tag S B S).up.eval _+index.eval _=_;rw [Term.lifted,index_value,(terms S B S v).2.2.1]
    rw [z];have lo:i.val<Q:=by have:=i.isLt;dsimp only [Q,size];omega
    have read:=flags (Fin.last s) _ lo;change m (a+s*Q+i.val:ℕ)=decide (FiniteThreshold.number (desc (Fin.last s))=i.val) at read
    rw [read,decide_eq_true_eq];apply and_iff_right;have:=sub (Fin.last s);change a+s*Q+Q≤cap at this;omega
  rw [legal]
  change ( (¬∃i<s,¬_) ∧ ∃o<s,_)↔_
  constructor
  · rintro ⟨every,⟨o,ho,target⟩⟩;refine ⟨?_,⟨⟨o,ho⟩,(out ⟨o,ho⟩).mp target⟩⟩
    intro i;apply (check i).mp;by_contra bad;exact every ⟨i.val,i.isLt,bad⟩
  · rintro ⟨every,⟨o,target⟩⟩;refine ⟨?_,⟨o.val,o.isLt,(out o).mpr target⟩⟩
    rintro ⟨i,hi,bad⟩;exact bad ((check ⟨i,hi⟩).mpr (every _))
#print axioms original
end Paper7.PermissionFixedSyntaxScan
