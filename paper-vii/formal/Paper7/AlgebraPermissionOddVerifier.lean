import Paper7.ReductionVerifierCNF
import Paper7.WordSimulationDivision

/-! The actual two-branch Boolean circuit and its width-three definitional
CNF realize twice the number of accepting old witnesses plus one. -/
namespace Paper7.PermissionOddVerifier
open WordSimulation WordSimulation.GateClauses DefinitionalCNF
open scoped Classical

variable {n:ℕ} (B:Block (Fin n) Unit)
abbrev In (n:ℕ):=Fin n⊕Bool

def circuit : Block (In n) Unit :=
  Block.combine (· || ·)
    (Block.combine (fun a v=>!a && v) (Block.input (.inr false))
      (Block.combine (fun a v=>!a && v) (Block.input (.inr true)) (Division.allZero n Sum.inl)))
    (Block.combine (· && ·) (Block.input (.inr false)) (.seq (.wire Sum.inl) B))

def assign (active free:Bool) (x:Fin n→Bool):In n→Bool:=Sum.elim x (fun b=>if b then free else active)

theorem active (b:Bool) (x:Fin n→Bool):(circuit B).run (assign true b x) ()=B.run x ():=by
  simp [circuit,assign,Block.run]

theorem special (b:Bool) (x:Fin n→Bool):(circuit B).run (assign false b x) ()=true ↔ b=false ∧ ∀i,x i=false := by
  simp [circuit,assign,Block.run]

theorem reconstruct (a:In n→Bool):assign (a (.inr false)) (a (.inr true)) (a ∘ Sum.inl)=a:=by
  funext i;rcases i with i|b;exact rfl;cases b <;> rfl

abbrev Accept {I:Type} (b:Block I Unit):={x:I→Bool // b.run x ()=true}

noncomputable def equiv : Unit⊕(Bool×Accept B)≃Accept (circuit B) := by
  let map_ : Unit⊕(Bool×Accept B)→Accept (circuit B):=fun z=>match z with
    | .inl _=>⟨assign false false (fun _=>false),(special B false _).mpr ⟨rfl,fun _=>rfl⟩⟩
    | .inr (b,x)=>⟨assign true b x.val,(active B b x.val).trans x.property⟩
  apply Equiv.ofBijective map_
  constructor
  · rintro (⟨⟩|⟨b,x⟩) (⟨⟩|⟨b',x'⟩) eq
    · rfl
    · have eq':false=true:=congrArg (fun v:Accept (circuit B)=>v.val (.inr false)) eq;contradiction
    · have eq':true=false:=congrArg (fun v:Accept (circuit B)=>v.val (.inr false)) eq;contradiction
    · apply congrArg Sum.inr
      exact Prod.ext (congrArg (fun v:Accept (circuit B)=>v.val (.inr true)) eq)
        (Subtype.ext (funext (fun i=>congrArg (fun v:Accept (circuit B)=>v.val (.inl i)) eq)))
  · rintro ⟨v,ok⟩
    let x:=v ∘ Sum.inl
    let b:=v (.inr true)
    have both:=reconstruct v
    cases side:v (.inr false) with
    | false=>
      have good:assign false b x=v:=by rwa [side] at both
      have prop:=(special B b x).mp (good ▸ ok)
      refine ⟨.inl (),Subtype.ext (Eq.trans ?_ good)⟩
      rw [prop.1,funext prop.2]
    | true=>
      have good:assign true b x=v:=by rwa [side] at both
      have yes:B.run x ()=true:=(active B b x).symm.trans (good ▸ ok)
      exact ⟨.inr (b,⟨x,yes⟩),Subtype.ext good⟩

theorem price : (circuit B).gates=B.gates+n+5 := by
  simp [circuit,Block.gates];omega

theorem count : Nat.card (Accept (circuit B))=2*Nat.card (Accept B)+1 := by
  rw [←Nat.card_congr (equiv B),Nat.card_sum,Nat.card_prod];simp;omega

noncomputable def solutions {I:Type} (c:Block I Unit):
    {z:I⊕Aux c→Bool // Holds (accepted c ()) z}≃Accept c where
  toFun z:=⟨z.val ∘ Sum.inl,((accepted_iff c () _ _).mp (by
    have eq:Sum.elim (z.val ∘ Sum.inl) (z.val ∘ Sum.inr)=z.val:=by funext i;cases i <;> rfl
    exact eq ▸ z.property)).2⟩
  invFun x:=⟨Sum.elim x.val (gateValues c x.val),(accepted_iff ..).mpr ⟨rfl,x.property⟩⟩
  left_inv z:=by
    have eq:Sum.elim (z.val ∘ Sum.inl) (z.val ∘ Sum.inr)=z.val:=by funext i;cases i <;> rfl
    have val:=((accepted_iff c () _ _).mp (eq ▸ z.property)).1
    apply Subtype.ext;funext i;cases i with
    | inl a=>rfl
    | inr j=>exact (congrFun val j).symm
  right_inv _:=rfl

theorem cnf :
    Nat.card {z:In n⊕Aux (circuit B)→Bool // Holds (accepted (circuit B) ()) z}=2*Nat.card (Accept B)+1 ∧
    (accepted (circuit B) ()).length≤4*(B.gates+n+5)+1 ∧ ∀c∈accepted (circuit B) (),c.length≤3 := by
  refine ⟨(Nat.card_congr (solutions (circuit B))).trans (count B),?_⟩
  simpa only [price] using accepted_size (circuit B) ()

#print axioms equiv
#print axioms price
#print axioms cnf
end Paper7.PermissionOddVerifier
