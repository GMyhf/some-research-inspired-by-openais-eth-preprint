import Paper7.NativeArithmeticHandoffMove

namespace Paper7.NativeArithmeticFile.Handoff
open WordSimulation WordSimulation.MultiTape Streaming

theorem color_data (n j : ℕ) (z : ℤ) (h : Fin 9) :
    (if z=((n-(j+1):ℕ):ℤ) then
      (if j<n then writeFlag (parameter true (n-j) n z) else parameter true (n-j) n z) h
      else parameter true (n-j) n z h)=parameter true (n-(j+1)) n z h:=by
  by_cases pos:j<n
  · rw [if_pos pos,show n-(j+1)=(n-j)-1 from by omega]
    exact extend_interval (n-j) n (by omega) (by omega) z h
  · have a:n-j=0:=by omega
    have b:n-(j+1)=0:=by omega
    simp [pos,a,b]

theorem step_color (ns : Fin 3→ℕ) (fs xs : List Bool) (j : ℕ) :
    MultiTape.step machine (pending ns fs xs j)=ready ns fs xs (j+1):=by
  let P:=pending ns fs xs j
  have hit : command (read P)=some (color (read P) (live ns j)):=by
    unfold command;rw [show decode (reg (read P))=.paint (live ns j) from control_read ..]
  rw [fetch_step P _ hit]
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i;change _+displacement 1=_;rw [show displacement 1=0 from rfl,add_zero];rfl
  · apply group_ext
    · intro i;funext z h
      simp only [P,color,peek_letter,pending,cfg,group_param,live,decide_eq_true_eq,remain]
      have q:=color_data (ns i) j z h
      by_cases here : z=((ns i-(j+1):ℕ):ℤ)
      · subst z;exact q
      · simpa only [if_neg here] using q
    · funext z h;simp only [P,color,peek_letter,pending,cfg,group_x]
      split_ifs with eq <;> simp [eq]
    · funext z h;simp only [P,color,peek_letter,pending,cfg,group_y]
      split_ifs with eq <;> simp [eq]

def peak (ns : Fin 3→ℕ):=max (ns 0) (max (ns 1) (ns 2))
theorem bounded (ns : Fin 3→ℕ) (i : Fin 3) : ns i≤peak ns:=by
  fin_cases i <;> simp [peak]
theorem positive_head (ns : Fin 3→ℕ) (j : ℕ) (h : j<peak ns) : ∃i,j<ns i:=by
  by_contra! none_;have a:=none_ 0;have b:=none_ 1;have c:=none_ 2
  unfold peak at h;omega
theorem advance_all (ns : Fin 3→ℕ) (fs xs : List Bool) (size : ns 0=xs.length) (j : ℕ) (permitted : j≤peak ns) :
    MultiTape.run machine (ready ns fs xs 0) (2*j)=ready ns fs xs j:=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    have live_:=positive_head ns j (by omega)
    rw [Nat.mul_succ];change MultiTape.step machine (MultiTape.step machine (MultiTape.run machine (ready ns fs xs 0) (2*j)))=_
    rw [ih (by omega),step_advance ns fs xs j size live_,step_color]

def settled (ns : Fin 3→ℕ) (fs xs : List Bool):=
  cfg .walk ns (fun _=>0) (fun _=>0) true xs xs.length (fs++xs) (fs++xs).length

theorem all_zero (ns : Fin 3→ℕ) (fs xs : List Bool) (size : ns 0=xs.length) : ready ns fs xs (peak ns)=settled ns fs xs:=by
  have zero : remain ns (peak ns)=fun _=>0:=funext (fun i=>Nat.sub_eq_zero_of_le (bounded ns i))
  have done_ : xs.length≤peak ns:=size ▸ bounded ns 0
  simp [ready,settled,zero,payload,List.take_of_length_le done_,Nat.min_eq_right done_]

end Paper7.NativeArithmeticFile.Handoff
#print axioms Paper7.NativeArithmeticFile.Handoff.advance_all
