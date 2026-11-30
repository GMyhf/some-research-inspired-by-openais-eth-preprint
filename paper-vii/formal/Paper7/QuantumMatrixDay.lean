import Paper7.QuantumMatrixLedger

/-! One real gate date updates all original wires in numerical order.
Every earlier date survives the entire sweep; no whole-bank
initialization is assumed even on the first source gate. -/
namespace Paper7.QuantumMatrixPass
open QuantumGates QuantumFrontier QuantumCircuit QuantumCyclotomic QuantumSegments QuantumGateWalk
open QuantumMatrixBlocks NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
def decode :List Bool→ℕ | []=>0 | b::s=>b.toNat+2*decode s
theorem decodes (xs:List Bool):BitStream.low xs.length (decode xs) []=xs:=by
  induction xs with
  | nil=>rfl
  | cons b xs ih=>
    rw [List.length_cons,decode,BitStream.low]
    have d:(b.toNat+2*decode xs)/2=decode xs:=by cases b <;>simp;omega
    have bit:decide ((b.toNat+2*decode xs)%2=1)=b:=by cases b <;>simp
    rw [d,bit,ih]
def read (w a:ℕ) (m:ℤ→Bool):Matrix2 Word:=fun y x=>QuantumPolynomial.unpack (fun i=>(decode (view m (a+QuantumMatrixProgram.position y x i*w) w):ℕ))
theorem read_ (w a:ℕ) (m:ℤ→Bool):Holds w a m (read w a m):=by
  intro y x i;rw [read,QuantumPolynomial.unpacked,Int.cast_natCast,encode_cast]
  let xs:=view m (a+QuantumMatrixProgram.position y x i*w) w
  exact (view_length m _ w ▸ decodes xs).symm
theorem run_day (L B t:ℕ) (g:Gate n) (m:ℤ→Bool) (A:Fin n→Matrix2 Word) (fit:n≤L)
    (first_:∀u,t=0→A u=ident) (previous:∀u,0<t→Holds (width L) (result L (t-1) u.val) m (A u)):
    let v:=regs (parameters L n B) t g;let q:=rows 0 m (day.rows v)
    agree (base L t 0) q m ∧ ∀u:Fin n,Holds (width L) (result L t u.val) q (QuantumGateStepBanks.advance g u (A u)):=by
  let v:=regs (parameters L n B) t g;let action_:=fun j=>action.rows (extend v j)
  have prefix_ (j:ℕ) (bound:j≤n):
      let q:=rows 0 m ((List.range j).flatMap action_)
      agree (base L t 0) q m ∧ ∀u:Fin n,u.val<j→Holds (width L) (result L t u.val) q (QuantumGateStepBanks.advance g u (A u)):=by
    induction j with
    | zero=>exact ⟨fun _ _=>rfl,fun _ h=>False.elim (by omega)⟩
    | succ j ih=>
      let u:Fin n:=⟨j,by omega⟩;let q:=rows 0 m ((List.range j).flatMap action_)
      obtain ⟨old,done⟩:=ih (by omega)
      have owned (pos:0<t):Holds (width L) (result L (t-1) j) q (A u):=
        below _ _ _ _ _ _ (previous u pos) old (room (after _ _ _ _ _ (by omega) (u.isLt.le.trans fit)))
      obtain ⟨save,now⟩:=one_step L B t g u q (A u) (first_ u) owned fit
      have lo:base L t 0≤base L t j:=Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.zero_le _) _)) _
      simp only [List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
      refine ⟨fun a ha=>(save a (ha.trans_le lo)).trans (old a ha),?_⟩;intro i hi
      by_cases eq:i.val=j
      · have d:i=u:=Fin.ext eq;subst i;exact now
      · have earlier:i.val<j:=by omega
        exact below _ _ _ _ _ _ (done i earlier) save (room (Nat.add_lt_add_left earlier _))
  obtain ⟨past,out⟩:=prefix_ n le_rfl
  exact ⟨past,fun u=>out u u.isLt⟩
theorem frozen (L B t:ℕ) (g:Gate n) (m:ℤ→Bool) (fit:n≤L):
    agree L (rows 0 m (day.rows (regs (parameters L n B) t g))) m:=by
  let A:=fun u:Fin n=>if t=0 then ident else read (width L) (result L (t-1) u.val) m
  have h:=run_day L B t g m A fit (fun _ eq=>if_pos eq) (by intro u pos;change Holds _ _ _ (if t=0 then _ else _);rw [if_neg (by omega)];exact read_ (width L) (result L (t-1) u.val) m)
  exact fun j hj=>h.1 j (hj.trans_le (Nat.le_add_right L _))
#print axioms run_day
end Paper7.QuantumMatrixPass
