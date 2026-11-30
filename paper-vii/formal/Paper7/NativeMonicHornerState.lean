import Paper7.NativeMonicHornerHeight
import Paper7.NativeBinaryWords

namespace Paper7.NativeMonicHorner
open PermissionCompanion FinitePrecision

theorem insert_zero (c a:Fin (n+1)→ℤ) (z:ℤ):insert c a z 0=z-a (Fin.last n)*c 0:=by
  simp only [insert,move,shift,Fin.cases_zero,if_true]
  ring

theorem insert_succ (c a:Fin (n+1)→ℤ) (z:ℤ) (i:Fin n):
    insert c a z i.succ=a i.castSucc-a (Fin.last n)*c i.succ:=by
  simp [insert,move,shift,Fin.succ_ne_zero]

def state (c:Fin (n+1)→ℤ) (z:ℕ→ℤ) (len:ℕ):ℕ→Fin (n+1)→ℤ
  | 0=>fun _=>0
  | i+1=>insert c (state c z len i) (z (len-1-i))

theorem state_shift (c:Fin (n+1)→ℤ) (z:ℕ→ℤ) (len i:ℕ) (within:i≤len):
    state c z (len+1) i=state c (fun j=>z (j+1)) len i:=by
  induction i with
  | zero=>rfl
  | succ i ih=>
    rw [state,state,ih (by omega)]
    have idx:len+1-1-i=(len-1-i)+1:=by omega
    rw [idx]

theorem completed (c:Fin (n+1)→ℤ) (z:ℕ→ℤ) (len:ℕ):
    state c z len len=reduce c ((List.range len).map z):=by
  induction len generalizing z with
  | zero=>rfl
  | succ len ih=>
    rw [state,state_shift c z len len le_rfl,ih]
    have idx:len+1-1-len=0:=by omega
    rw [idx,List.range_succ_eq_map,List.map_cons,List.map_map,reduce]
    rfl

theorem cast_zero (c a:Fin (n+1)→ℤ) (z:ℤ) (w:ℕ):
    (insert c a z 0:Word w)=(z:Word w)-(a (Fin.last n):Word w)*(c 0:Word w):=by
  rw [insert_zero,Int.cast_sub,Int.cast_mul]

theorem cast_succ (c a:Fin (n+1)→ℤ) (z:ℤ) (w:ℕ) (i:Fin n):
    (insert c a z i.succ:Word w)=(a i.castSucc:Word w)-(a (Fin.last n):Word w)*(c i.succ:Word w):=by
  rw [insert_succ,Int.cast_sub,Int.cast_mul]

end Paper7.NativeMonicHorner
#print axioms Paper7.NativeMonicHorner.completed
