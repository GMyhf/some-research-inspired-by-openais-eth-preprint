import Paper7.GlobalParitySourceLanes
import Paper7.GlobalParityHamiltonianHard

/-! A fixed source test for the four kinds of numerical arc. The only
nonpublic input is the original signed CNF on the input tape. -/
namespace Paper7.GlobalParitySourceArc
open DefinitionalCNF PermissionDiagonalOrder GlobalParityHamiltonianGraph GlobalParityHamiltonianSource
open GlobalParitySourceLogic GlobalParitySourceLanes WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
inductive Label (d:ℕ) where
  | mark (c:Term d)
  | port (p:Term d) (j:Fin 3)
def Label.up:Label d→Label (d+1)
  | .mark c=>.mark c.up
  | .port p j=>.port p.up j
def Label.means (v:Fin d→ℕ):Label d→Vertex n m h→Prop
  | .mark c,.inl i=>c.eval v=i.val
  | .port t j,.inr (p,k)=>t.eval v=p.val ∧ j=k
  | _,_=>False
theorem raised (v:Fin d→ℕ) (l:Label d) (z:ℕ) (u:Vertex n m h) (eq:l.means v u):l.up.means (extend v z) u:=by
  rcases l with c|⟨p,i⟩ <;>rcases u with k|⟨q,j⟩ <;>simp only [Label.up,Label.means,Term.lifted] at eq ⊢ <;>assumption
def value (p:Prop) [Decidable p]:Query d:=eq_ (.constant (decide p).toNat) (.constant 1)
theorem truth (F:CNF (Fin n)) (v:Fin d→ℕ) (p:Prop) [Decidable p]:(value p).holds F v↔p:=by
  change (decide p).toNat=1↔p;by_cases h:p <;>simp [h]
def add1 (a:Term d):=a.plus (.constant 1)
def markMark (N M x y:Term d):Query d:=
  .and (.not (lt_ x (N.plus M))) (.or (eq_ y (add1 x)) (.and (eq_ x ((N.plus M).plus (.constant 2))) (eq_ y (.constant 0))))
def enter (N H x p:Term d) (j:Fin 3):Query d:=
  .or (.and (value (j=0)) (.and (.named false p x) (first_ N H p))) (.and (value (j=2)) (.named true p x))
def leave (N H p y:Term d) (j:Fin 3):Query d:=
  let predecessor:=y.minus (.constant 1)
  .and (lt_ (.constant 0) y) (.or (.and (value (j=2)) (.and (.named false p predecessor) (last_ N H p)))
    (.and (value (j=0)) (.named true p predecessor)))
def cross (N M H p q:Term d) (j k:Fin 3):Query d:=
  .or (.and (eq_ p q) (value (j.val+1=k.val ∨ k.val+1=j.val)))
    (.or (.and (value (j=2 ∧ k=0)) (next_ N H p q))
      (.and (value (j=0 ∧ k=2)) (.and (sameRow N M p q) (lt_ p q))))
def arc (N M H:Term d):Label d→Label d→Query d
  | .mark x,.mark y=>markMark N M x y
  | .mark x,.port p j=>enter N H x p j
  | .port p j,.mark y=>leave N H p y j
  | .port p j,.port q k=>cross N M H p q j k
theorem source (F:CNF (Fin n)) (N M H:Term d) (v:Fin d→ℕ) (nn:N.eval v=n) (mm:M.eval v=F.length) (hh:H.eval v=total F)
    (l r:Label d) (x y:Vertex n F.length (total F)) (lx:l.means v x) (ry:r.means v y):
    (arc N M H l r).holds F v↔(table F).arc x y:=by
  rcases l with a|⟨p,j⟩ <;>rcases x with A|⟨i,J⟩ <;>rcases r with b|⟨q,k⟩ <;>rcases y with B|⟨t,K⟩ <;>
    simp only [Label.means] at lx ry <;>try contradiction
  · change ((¬(lt_ a (N.plus M)).holds F v) ∧ (b.eval v=a.eval v+1 ∨ (a.eval v=N.eval v+M.eval v+2 ∧ b.eval v=0)))↔_
    rw [lt_ok];change ((¬a.eval v<N.eval v+M.eval v) ∧ _) ↔ _
    rw [nn,mm,lx,ry];exact and_congr_left' (by omega)
  · obtain ⟨qt,rfl⟩:=ry
    change ((value (k=0)).holds F v ∧ (Query.named false q a).holds F v ∧ (first_ N H q).holds F v ∨ (value (k=2)).holds F v ∧ (Query.named true q a).holds F v)↔_
    rw [truth,truth,var_ F q a v t qt,row_ F q a v t qt,first_ok F N H q v t nn hh qt,lx]
    change (_∧_∧_∨_∧_) ↔ (_∧_∧_∨_∧_);tauto
  · obtain ⟨pi,rfl⟩:=lx
    let z:=b.minus (.constant 1)
    change ((lt_ (.constant 0) b).holds F v ∧ ((value (j=2)).holds F v ∧ (Query.named false p z).holds F v ∧ (last_ N H p).holds F v ∨
      (value (j=0)).holds F v ∧ (Query.named true p z).holds F v))↔_
    rw [lt_ok,truth,truth,var_ F p z v i pi,row_ F p z v i pi,last_ok F N H p v i nn hh pi,ry]
    change (0<B.val ∧ (j=2 ∧ _=b.eval v-1 ∧ _ ∨ j=0 ∧ _=b.eval v-1)) ↔ (j=2 ∧ B.val=_+1 ∧ _ ∨ j=0 ∧ B.val=_+1)
    rw [ry];constructor
    · rintro ⟨pos,h⟩;rcases h with ⟨s,t,l⟩|⟨s,t⟩
      · exact Or.inl ⟨s,by omega,l⟩
      · exact Or.inr ⟨s,by omega⟩
    · rintro (⟨s,t,l⟩|⟨s,t⟩)
      · exact ⟨by omega,Or.inl ⟨s,by omega,l⟩⟩
      · exact ⟨by omega,Or.inr ⟨s,by omega⟩⟩
  · obtain ⟨pi,rfl⟩:=lx;obtain ⟨qt,rfl⟩:=ry
    change ((p.eval v=q.eval v ∧ (value _).holds F v) ∨ (value _).holds F v ∧ (next_ N H p q).holds F v ∨
      (value _).holds F v ∧ (sameRow N M p q).holds F v ∧ (lt_ p q).holds F v) ↔ _
    simp only [truth,next_ok F N H p q v i t nn hh pi qt,rows_ F N M p q v i t nn mm pi qt,lt_ok,pi,qt,Fin.val_inj]
    change (_∧_ ∨ (_∧_)∧_ ∨ (_∧_)∧_∧_) ↔ (_∧_ ∨ _∧_∧_ ∨ _∧_∧_∧_);tauto
#print axioms source
end Paper7.GlobalParitySourceArc
