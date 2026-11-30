import Paper7.FinitePrecisionBitStream
import Paper7.TruthComposition

/-! Executable streaming descriptions for genuine predecessor-indexed
NAND and truth-table programs. Decoding rechecks the bound at each gate. -/

namespace Paper7.BitStream

open SharedCircuit

variable {I : Type} {G : ℕ → Type}

def emptyEquiv (G : ℕ → Type) : Program G 0 ≃ Unit where
  toFun := fun _=>()
  invFun := fun _=>.empty
  left_inv := fun | .empty=>rfl
  right_inv := fun x=>by cases x; rfl

def stepEquiv (G : ℕ → Type) (k:ℕ) : Program G (k+1) ≃ G k×Program G k where
  toFun := fun | .push p g=>(g,p)
  invFun := fun z=>.push z.2 z.1
  left_inv := fun | .push _ _=>rfl
  right_inv := fun _=>rfl

def program (record : ∀k,Codec (G k)) : (n:ℕ)→Codec (Program G n)
  | 0=>Codec.unit.via (emptyEquiv G)
  | n+1=>((record n).pair (program record n)).via (stepEquiv G n)

theorem program_cost (record : ∀k,Codec (G k)) {n:ℕ} (p:Program G n) (W:ℕ)
    (h:∀k<n,∀g,(record k).size g≤W) : (program record n).size p≤n*W := by
  induction p with
  | empty=>simp [program,Codec.via,Codec.unit]
  | @push k p g ih=>
    have hg:=h k (by omega) g
    have hp:=ih (fun j hj=>h j (by omega))
    change (record k).size g+(program record k).size p≤_
    rw [Nat.succ_mul];omega

abbrev File (G : ℕ → Type) := (n:ℕ)×Program G n×Fin n

def dag (record : ∀k,Codec (G k)) : Codec (File G) :=
  header.sigma (fun n=>(program record n).pair (address n))

theorem dag_price (record : ∀k,Codec (G k)) {n:ℕ} (p:Program G n) (out:Fin n) (W:ℕ)
    (h:∀k<n,∀g,(record k).size g≤W) :
    (dag record).size ⟨n,p,out⟩≤2*addressWidth (n+1)+1+n*W+addressWidth n := by
  have hp:=program_cost record p W h
  change 2*addressWidth (n+1)+1+((program record n).size p+addressWidth n)≤_
  omega

def nandEquiv (I : Type) (k : ℕ) : BoolGate I k ≃ Bool⊕(I⊕(Fin k×Fin k)) where
  toFun := fun | .constant b=>.inl b | .input i=>.inr (.inl i) | .nand a b=>.inr (.inr (a,b))
  invFun := fun | .inl b=>.constant b | .inr (.inl i)=>.input i | .inr (.inr (a,b))=>.nand a b
  left_inv := fun g=>by cases g <;> rfl
  right_inv := fun | .inl _=>rfl | .inr (.inl _)=>rfl | .inr (.inr _)=>rfl

def nandRecord (a:Codec I) (k:ℕ) : Codec (BoolGate I k) :=
  (Codec.flag.either (a.either ((address k).pair (address k)))).via (nandEquiv I k)

theorem nand_cost (a:Codec I) (w k:ℕ) (h:∀i,a.size i≤w) (g:BoolGate I k) :
    (nandRecord a k).size g≤2+w+2*addressWidth k := by
  cases g with
  | input i=>have hi:=h i; change a.size i+1+1≤_; omega
  | constant b=>change 1+1≤_; omega
  | nand i j=>change addressWidth k+addressWidth k+1+1≤_; omega

abbrev Table := (Bool×Bool)×(Bool×Bool)

def tableEquiv : (Bool→Bool→Bool) ≃ Table where
  toFun := fun f=>((f false false,f false true),(f true false,f true true))
  invFun := fun p x y=>if x then (if y then p.2.2 else p.2.1) else (if y then p.1.2 else p.1.1)
  left_inv := by intro f; funext x y; cases x <;> cases y <;> rfl
  right_inv := by rintro ⟨⟨w,x⟩,⟨y,z⟩⟩; rfl

def truthEquiv (I : Type) (k : ℕ) :
    TruthCNF.Gate I k ≃ Bool⊕(I⊕((Bool→Bool→Bool)×(Fin k×Fin k))) where
  toFun := fun | .constant b=>.inl b | .input i=>.inr (.inl i) | .binary f a b=>.inr (.inr (f,a,b))
  invFun := fun | .inl b=>.constant b | .inr (.inl i)=>.input i | .inr (.inr (f,a,b))=>.binary f a b
  left_inv := fun g=>by cases g <;> rfl
  right_inv := fun | .inl _=>rfl | .inr (.inl _)=>rfl | .inr (.inr _)=>rfl

def tab : Codec (Bool→Bool→Bool) := ((Codec.flag.pair .flag).pair (Codec.flag.pair .flag)).via tableEquiv

def truthRecord (a:Codec I) (k:ℕ) : Codec (TruthCNF.Gate I k) :=
  (Codec.flag.either (a.either (tab.pair ((address k).pair (address k))))).via (truthEquiv I k)

theorem truth_cost (a:Codec I) (w k:ℕ) (h:∀i,a.size i≤w) (g:TruthCNF.Gate I k) :
    (truthRecord a k).size g≤6+w+2*addressWidth k := by
  cases g with
  | input i=>have hi:=h i; change a.size i+1+1≤_; omega
  | constant b=>change 1+1≤_; omega
  | binary f i j=>change 4+(addressWidth k+addressWidth k)+1+1≤_; omega

def circuitEquiv (I : Type) : TruthComposition.Circuit I ≃ File (TruthCNF.Gate I) where
  toFun := fun c=>⟨c.length,c.body,c.output⟩
  invFun := fun ⟨n,b,o⟩=>⟨n,b,o⟩
  left_inv := fun _=>rfl
  right_inv := fun _=>rfl

def circuit (a:Codec I) : Codec (TruthComposition.Circuit I) := (dag (truthRecord a)).via (circuitEquiv I)

def circuitBound (n w:ℕ) := 2*addressWidth (n+1)+1+n*(6+w+2*addressWidth n)+addressWidth n

theorem circuit_bound (a:Codec I) (w:ℕ) (h:∀i,a.size i≤w) (c:TruthComposition.Circuit I) :
    (circuit a).size c≤circuitBound c.length w := by
  apply dag_price
  intro k hk g
  exact (truth_cost a w k h g).trans (by have:=width_mono hk.le; omega)

theorem nand_bound (a:Codec I) (w:ℕ) (h:∀i,a.size i≤w) {n:ℕ}
    (p:Program (BoolGate I) n) (out:Fin n) :
    (dag (nandRecord a)).size ⟨n,p,out⟩≤2*addressWidth (n+1)+1+n*(2+w+2*addressWidth n)+addressWidth n := by
  apply dag_price
  intro k hk g
  exact (nand_cost a w k h g).trans (by have:=width_mono hk.le; omega)

theorem circuit_round_trip (a:Codec I) (c:TruthComposition.Circuit I) :
    (circuit a).parse ((circuit a).bits c)=some (c,[]) := (circuit a).parse_bits c

#print axioms circuit_round_trip
#print axioms nand_bound
#print axioms circuit_bound

end Paper7.BitStream
