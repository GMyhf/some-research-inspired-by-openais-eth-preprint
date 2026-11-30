import Paper7.OrdinaryMenuLiteralGraph

/-! Below any fixed level there are finitely many actual indexed
width-three source files, including every empty clause and unused name.
Rows and their literal positions are encoded in their original order. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteFormulas
open DefinitionalCNF NativeDfsControl.Files NativeValueOracle

abbrev Small (b:ℕ):={p:Formula//lam p<b}
abbrev Row (n:ℕ):=(w:Fin 4)×(Fin w.val→(Fin n×Bool))
abbrev Code (b:ℕ):=(n:Fin (2^b+1))×(m:Fin (2^b+1))×(Fin m.val→Row n.val)

theorem small_size (p:Formula) (b:ℕ) (h:lam p<b):p.n+p.m≤2^b:=by
  have room:=(PermissionUniversalSchedule.sizes (s0 p) (length_ p)).2.1
  have old:p.n+p.m≤64*PermissionUniversalSchedule.input (s0 p) (length_ p):=by
    unfold s0 PermissionUniversalSchedule.input
    omega
  exact (old.trans room).trans (Nat.pow_le_pow_right (by decide) h.le)

def encode {b:ℕ} (a:Small b):Code b:=
  let p:=a.val
  let bound:=small_size p b a.property
  ⟨⟨p.n,by omega⟩,⟨p.m,by omega⟩,fun i=>
    let c:=p.F.get i
    ⟨⟨c.length,Nat.lt_succ_of_le (p.three c (List.get_mem ..))⟩,c.get⟩⟩

def decode {b:ℕ} (k:Code b):Formula where
  n:=k.1.val
  F:=List.ofFn (fun i=>List.ofFn (k.2.2 i).2)
  three:=by
    intro c member
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp member
    rw [List.length_ofFn]
    exact Nat.le_of_lt_succ (k.2.2 i).1.isLt

theorem left_inverse {b:ℕ} (a:Small b):decode (encode a)=a.val:=by
  rcases a with ⟨⟨n,F,wide⟩,small⟩
  dsimp only [decode,encode]
  congr 1
  simp only [List.ofFn_get]
  exact List.ofFn_get F

instance (b:ℕ):Finite (Small b):=Finite.of_injective (encode (b:=b)) (fun x y h=>
  Subtype.ext ((left_inverse x).symm.trans ((congrArg decode h).trans (left_inverse y))))

#print axioms small_size
#print axioms left_inverse
end Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteFormulas
