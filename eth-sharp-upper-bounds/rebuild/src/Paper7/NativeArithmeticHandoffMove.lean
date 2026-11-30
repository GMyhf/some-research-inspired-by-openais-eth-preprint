import Paper7.NativeArithmeticHandoffControl

namespace Paper7.NativeArithmeticFile.Handoff
open WordSimulation WordSimulation.MultiTape Streaming

theorem peek_letter (C : Config 5 5 9) (i : Fin 5) : peek (read C) i=C.tape i (C.head i):=rfl

theorem group_ext {f g : Fin 5→α} (pars : ∀i,f (slot i)=g (slot i)) (word : f 3=g 3) (out : f 4=g 4) : f=g:=by
  funext i;refine Fin.lastCases out (fun j=>?_) i;exact Fin.lastCases word pars j

theorem remaining_head (n j : ℕ) :
    ((n-j:ℕ):ℤ)+displacement (if j<n then 0 else 1)=((n-(j+1):ℕ):ℤ):=by
  by_cases p:j<n <;> simp [p,displacement] <;> omega

theorem data_head (n j : ℕ) :
    ((min j n:ℕ):ℤ)+displacement (if j<n then 2 else 1)=((min (j+1) n:ℕ):ℤ):=by
  by_cases p:j<n
  · rw [if_pos p,Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)];simp [displacement]
  · rw [if_neg p,Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)];simp [displacement]

theorem payload_length (fs xs : List Bool) (j : ℕ) : (payload fs xs j).length=fs.length+min j xs.length:=by simp [payload]
theorem new_payload (fs xs : List Bool) (j : ℕ) (inside : j<xs.length) :
    payload fs xs (j+1)=payload fs xs j++[xs[j]]:=by unfold payload;rw [List.take_succ_eq_append_getElem inside,List.append_assoc]
theorem same_payload (fs xs : List Bool) (j : ℕ) (stop : xs.length≤j) :
    payload fs xs (j+1)=payload fs xs j:=by simp [payload,List.take_of_length_le stop,List.take_of_length_le (show xs.length≤j+1 by omega)]

theorem advance_output (ns : Fin 3→ℕ) (fs xs : List Bool) (j : ℕ) (size : ns 0=xs.length) (z : ℤ) (h : Fin 9) :
    (if z=((payload fs xs j).length:ℤ) then
      (if live ns j 0 then writeBit (matrixTape (payload fs xs j) z)
        (bitTape xs ((min j xs.length:ℕ):ℤ) 0) else matrixTape (payload fs xs j) z) h
      else matrixTape (payload fs xs j) z h)=matrixTape (payload fs xs (j+1)) z h:=by
  by_cases yes:j<xs.length
  · simp only [live,size,decide_eq_true yes,if_true,Nat.min_eq_left yes.le,bitTape,stepBit xs j yes,new_payload fs xs j yes]
    exact matrix_bit .. 
  · simp [live,size,yes,same_payload fs xs j (by omega)]

theorem step_advance (ns : Fin 3→ℕ) (fs xs : List Bool) (j : ℕ) (size : ns 0=xs.length) (some_ : ∃i,j<ns i) :
    MultiTape.step machine (ready ns fs xs j)=pending ns fs xs j:=by
  let C:=ready ns fs xs j
  have hit : command (read C)=some (advance (read C) (live ns j)):=by
    change command (read (ready ns fs xs j))=_
    unfold command
    rw [show decode (reg (read (ready ns fs xs j)))=.walk from control_read ..,scanned]
    rw [if_pos (by simpa [live] using some_)]
  rw [fetch_step C _ hit]
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · apply group_ext
    · intro i;simp only [C,advance,ready,cfg,group_param,live,decide_eq_true_eq,remain];exact remaining_head ..
    · simp only [C,advance,ready,cfg,group_x,live,decide_eq_true_eq,size];exact data_head ..
    · simp only [C,advance,ready,cfg,group_y,live,decide_eq_true_eq,size,payload_length,Nat.cast_add]
      rw [add_assoc,data_head]
  · apply group_ext
    · intro i;funext z h
      simp only [C,advance,selected,ready,cfg,group_param]
      split_ifs with eq <;> simp [eq]
    · funext z h;simp only [C,advance,selected,ready,cfg,group_x]
      split_ifs with eq <;> simp [eq]
    · funext z h
      simp only [C,advance,peek_letter,ready,cfg,group_y,group_x]
      have bit:=advance_output ns fs xs j size z h
      by_cases at_ : z=((payload fs xs j).length:ℤ)
      · subst z;exact bit
      · simpa only [if_neg at_] using bit

end Paper7.NativeArithmeticFile.Handoff
#print axioms Paper7.NativeArithmeticFile.Handoff.step_advance
