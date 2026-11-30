import Paper7.AlgebraPermissionDivisionPhase

/-! Scan a dividend from most significant to least significant.
All quotient and remainder blocks have explicit addresses determined
before the dividend or divisor bits are read. -/
namespace Paper7.PermissionDivisionSweep
open NativeBinary WordSimulation.MultiTape Interpreter Flat PermissionDivisionPhase
  PermissionDivisionArithmetic

def base (w d i:ℕ):=d+stride w*i
def qslot (w d i:ℕ):=quo w (base w d i)
def rslot (w d i:ℕ):=rem w (base w d i)

theorem bounds (w d i:ℕ):qslot w d i+w≤base w d (i+1) ∧
    rslot w d i+w≤base w d (i+1) ∧ d≤base w d i:=by
  simp only [qslot,rslot,base,quo,rem,temp,sub,sel,PermissionDivisionSelect.dest,stride,Nat.mul_succ]
  omega

def stages (w b d:ℕ):(L a:ℕ)→List Row
  | 0,_=>[]
  | n+1,a=>stages w b d n (a+1)++code_ w b a (qslot w d n) (rslot w d n) (base w d (n+1))

theorem old (w b d n a:ℕ) (m:ℤ→Bool) (hb:b+w≤d) (j:ℕ) (hj:j<d):
    rows 0 m (stages w b d n a) j=m j:=by
  induction n generalizing a with
  | zero=>rfl
  | succ n ih=>
    have le:= (bounds w d (n+1)).2.2
    rw [stages,rows_append,lower _ _ _ _ _ _ _ (hb.trans le) j (hj.trans_le le),ih]

theorem value (w y b d:ℕ) (m:ℤ→Bool) (hy:0<y) (yw:y<2^w) (hb:b+w≤d)
    (bv:view m b w=BitStream.low w y [])
    (qz:view m (qslot w d 0) w=BitStream.low w 0 []) (rz:view m (rslot w d 0) w=BitStream.low w 0 [])
    (L a x:ℕ) (lw:L≤w) (ha:a+L≤d) (small:x<2^L) (av:view m a L=BitStream.low L x []):
    let R:=rows 0 m (stages w b d L a)
    view R (qslot w d L) w=BitStream.low w (x/y) [] ∧
      view R (rslot w d L) w=BitStream.low w (x%y) []:=by
  induction L generalizing a x with
  | zero=>have xz:x=0:=by simpa using small
          subst x;simpa [stages,rows] using And.intro qz rz
  | succ n ih=>
    let t:=rows 0 m (stages w b d n (a+1))
    have prefix_:=List.cons.inj av
    have half:x/2<2^n:=by rw [pow_succ] at small;omega
    obtain ⟨qv,rv⟩:=ih (a+1) (x/2) (by omega) (by omega) half prefix_.2
    have prev (j:ℕ) (hj:j<d):t j=m j:=old _ _ _ _ _ m hb j hj
    have bit:t a=decide (x%2=1):=(prev a (by omega)).trans prefix_.1
    have num:Nat.bit (t a) (x/2)=x:=by rw [bit,digit]
    have le:= (bounds w d (n+1)).2.2
    have use_:Nat.bit (t a) (x/2)<2^w:=by rw [num];exact small.trans_le (Nat.pow_le_pow_right (by decide) lw)
    have val:=PermissionDivisionPhase.value w b a (qslot w d n) (rslot w d n) (base w d (n+1)) (x/2) y t
      (hb.trans le) (bounds w d n).1 (bounds w d n).2.1 (by omega) hy yw use_
      ((below_view m t d b w prev hb).trans bv) qv rv
    rw [num] at val
    simpa only [stages,rows_append,qslot,rslot,t] using val

def start (w d:ℕ):List Row:=zeroRows w (rslot w d 0)++zeroRows w (qslot w d 0)
def rows_ (w a b d:ℕ):List Row:=start w d++stages w b d w a

theorem initialized (w d:ℕ) (m:ℤ→Bool):
    let t:=rows 0 m (start w d)
    (∀j:ℕ,j<d → t j=m j) ∧ view t (qslot w d 0) w=BitStream.low w 0 [] ∧
      view t (rslot w d 0) w=BitStream.low w 0 []:=by
  let r:=rslot w d 0;let q:=qslot w d 0;let t:=rows 0 m (zeroRows w r)
  have d0:d≤r:=by dsimp [r,rslot,rem,sub,sel,PermissionDivisionSelect.dest,base];omega
  have room:r+w≤q:=by dsimp [q,r,qslot,rslot,quo,rem,temp,sub,sel,PermissionDivisionSelect.dest,base];omega
  have old₂ (j:ℕ) (hj:j<q):rows 0 t (zeroRows w q) j=t j:=map_old _ _ _ _ _ t j hj
  simp only [start,rows_append]
  refine ⟨fun j hj=>(old₂ j (by omega)).trans (map_old _ _ _ r _ m j (by omega)),zero_value w q t,?_⟩
  exact (below_view t _ q r w old₂ room).trans (zero_value w r m)

theorem run_value (w a b d x y:ℕ) (m:ℤ→Bool) (hy:0<y) (xw:x<2^w) (yw:y<2^w) (ha:a+w≤d) (hb:b+w≤d)
    (av:view m a w=BitStream.low w x []) (bv:view m b w=BitStream.low w y []):
    let R:=rows 0 m (rows_ w a b d)
    (∀j:ℕ,j<d → R j=m j) ∧ view R (qslot w d w) w=BitStream.low w (x/y) [] ∧
      view R (rslot w d w) w=BitStream.low w (x%y) []:=by
  let t:=rows 0 m (start w d)
  obtain ⟨keep,qz,rz⟩:=initialized w d m
  rw [rows_,rows_append]
  exact ⟨fun j hj=>(old w b d w a t hb j hj).trans (keep j hj),
    value w y b d t hy yw hb ((below_view m t d b w keep hb).trans bv) qz rz w a x le_rfl ha xw
      ((below_view m t d a w keep ha).trans av)⟩

#print axioms value
#print axioms run_value
end Paper7.PermissionDivisionSweep
