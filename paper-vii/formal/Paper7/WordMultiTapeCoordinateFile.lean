import Paper7.WordMultiTapeBitStore

/-! A prefix file for the local-rule CNF. Time, tape, cell and digit addresses
are written separately in unary, so constructing a name needs only tags and
counter copies. No large integer rank, product division or random lookup
is required by this wire format. -/
namespace Paper7.WordSimulation.MultiTape.Rules
open BitStream DefinitionalCNF
variable {m u q k B N T O : ℕ}

def unaryFin (n : ℕ) : Codec (Fin n) where
  put i:=unary i.val
  parse xs:=do
    let (i,tail)←readUnary xs
    if h : i<n then return (⟨i,h⟩,tail) else none
  size i:=i.val+1
  parse_put:=by intro i tail;simp [unary_inverse,i.isLt]
  length_put:=fun i tail=>unary_length i.val tail

def windowFormat (q k B N : ℕ) : Codec (Window q k B N) :=
  let slot:=(unaryFin k).pair (unaryFin N)
  (unaryFin q).either (slot.either (slot.pair (unaryFin B)))

def actionFormat (q k B : ℕ) : Codec (Answer q k B) :=
  ((unaryFin q).either ((unaryFin k).pair (unaryFin B))).either ((unaryFin k).pair (unaryFin 3))

abbrev ShapeName (m q k B N T O : ℕ) := Fin m ⊕ ((Fin (T+1)×Window q k B N) ⊕
   ((Fin T×(Fin k×Fin B)) ⊕ ((Fin T×Answer q k B) ⊕ Fin O)))

def tags (m q k B N T O : ℕ) : Var m q k B N T O ≃ ShapeName m q k B N T O where
  toFun
    | .input i=>.inl i | .frame t z=>.inr (.inl (t,z))
    | .symbol t z=>.inr (.inr (.inl (t,z)))
    | .action t z=>.inr (.inr (.inr (.inl (t,z))))
    | .output i=>.inr (.inr (.inr (.inr i)))
  invFun
    | .inl i=>.input i | .inr (.inl (t,z))=>.frame t z
    | .inr (.inr (.inl (t,z)))=>.symbol t z
    | .inr (.inr (.inr (.inl (t,z))))=>.action t z
    | .inr (.inr (.inr (.inr i)))=>.output i
  left_inv:=by intro z;cases z <;> rfl
  right_inv:=by intro z;rcases z with i|⟨t,z⟩|⟨t,z⟩|⟨t,z⟩|i <;> rfl

def varFormat (m q k B N T O : ℕ) : Codec (Var m q k B N T O) :=
  let w := (unaryFin (T+1)).pair (windowFormat q k B N)
  let r := (unaryFin T).pair ((unaryFin k).pair (unaryFin B))
  let a := (unaryFin T).pair (actionFormat q k B)
  ((unaryFin m).either (w.either (r.either (a.either (unaryFin O))))).via (tags m q k B N T O)

def nameBound (m q k B N T O : ℕ) := m+q+k+B+N+T+O+14

theorem window_format (z : Window q k B N) : (windowFormat q k B N).size z≤q+k+B+N+3 := by
  rcases z with i|⟨j,i⟩|⟨⟨j,i⟩,h⟩ <;> simp [windowFormat,Codec.either,Codec.pair,unaryFin] <;> omega

theorem action_format (z : Answer q k B) : (actionFormat q k B).size z≤q+k+B+6 := by
  rcases z with (i|⟨j,h⟩)|⟨j,d⟩ <;> simp [actionFormat,Codec.either,Codec.pair,unaryFin] <;> omega

theorem var_size (z : Var m q k B N T O) : (varFormat m q k B N T O).size z≤nameBound m q k B N T O := by
  cases z with
  | input i=>change i.val+1+1≤_;unfold nameBound;omega
  | frame t z=>change t.val+1+(windowFormat q k B N).size z+1+1≤_;have :=window_format z;unfold nameBound;omega
  | symbol t z=>obtain ⟨j,h⟩:=z;change t.val+1+(j.val+1+(h.val+1))+1+1+1≤_;unfold nameBound;omega
  | action t z=>change t.val+1+(actionFormat q k B).size z+1+1+1+1≤_;have :=action_format z;unfold nameBound;omega
  | output i=>change i.val+1+1+1+1+1≤_;unfold nameBound;omega

def file (M : Machine q k B) (S : Start m u q k B) (T : ℕ) (port : Fin O→Window q k B (windowSize u T)) :=
  let c:=varFormat m q k B (windowSize u T) T O
  (formula c).bits (compile (program M S T port))

def fileBound (m q k B N T O : ℕ) :=
  let R:=programCount q k B N T O
  let A:=nameBound m q k B N T O
  1+4*R+(A+2)*((q+k*B+4)*(2*R))

theorem file_exact (M : Machine q k B) (S : Start m u q k B) (T : ℕ) (port : Fin O→Window q k B (windowSize u T)) :
    let c:=varFormat m q k B (windowSize u T) T O
    (formula c).parse (file M S T port)=some (compile (program M S T port),[]) ∧
    (file M S T port).length≤fileBound m q k B (windowSize u T) T O := by
  let N:=windowSize u T
  let F:=compile (program M S T port)
  let c:=varFormat m q k B N T O
  let A:=nameBound m q k B N T O
  let R:=programCount q k B N T O
  have count : F.length≤2*R := (compile_size _).trans (by rw [program_count])
  have width : ∀d∈F,d.length≤q+k*B+4 := compile_width _ _ (program_guards M S T port)
  have total : (F.map List.length).sum≤(q+k*B+4)*F.length := by
    clear_value F
    induction F with
    | nil=>simp
    | cons d F ih=>
      have dw:=width d List.mem_cons_self
      have rest:=ih (by simp at count; omega) (fun e h=>width e (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [Nat.mul_succ]
      omega
  refine ⟨(formula c).parse_bits F,?_⟩
  change ((formula c).bits F).length≤_
  rw [Codec.bit_length]
  apply (formula_price c F A var_size).trans
  change _≤1+4*R+(A+2)*((q+k*B+4)*(2*R))
  have small : 2*F.length≤4*R := by omega
  exact Nat.add_le_add (Nat.add_le_add_left small 1)
    (Nat.mul_le_mul_left _ (total.trans (Nat.mul_le_mul_left _ count)))

end Paper7.WordSimulation.MultiTape.Rules
#print axioms Paper7.WordSimulation.MultiTape.Rules.var_size
#print axioms Paper7.WordSimulation.MultiTape.Rules.file_exact
