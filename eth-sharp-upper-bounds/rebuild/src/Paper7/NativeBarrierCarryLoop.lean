import Paper7.NativeBarrierCarryArray

set_option maxHeartbeats 800000
namespace Paper7.NativeBarrierCarry
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial Matrix
def bank (base width ell e round:Term k):Term k:=
  base.plus (((Term.constant 4).times round).times (NativeJetStore.sizeT width ell e))
def weightBank (base width ell e round:Term k):Term k:=bank base width ell e round
def powerBank (base width ell e round:Term k):Term k:=
  base.plus (round.times (NativeJetStore.sizeT width ell e))
def keys (width ell e data powerAt states round:Term k):Cell→Term k:=Sum.elim
  (fun j=>offset (bank states width ell e round) width ell e (position j))
  (Sum.elim (fun j=>offset (weightBank data width ell e round) width ell e (position j))
    (fun _=>powerBank powerAt width ell e round))
def body (width ell e tableAt data powerAt states:Term k):Family (k+1):=
  let i:Term (k+1):=.var (Fin.last k)
  array width.up ell.up e.up tableAt.up
    (keys width.up ell.up e.up data.up powerAt.up states.up i)
    (bank states.up width.up ell.up e.up (i.plus (.constant 1))) 4
def loop (width ell e tableAt data powerAt states count:Term k):Family k:=
  .each count (body width ell e tableAt data powerAt states)
def sequence (width ell e tableAt data powerAt states:Term k) (v:Fin k→ℕ) (N:ℕ):List Row:=
  (List.range N).flatMap (fun i=>(body width ell e tableAt data powerAt states).rows (extend v i))
def forward {R:Type} [CommRing R] (weight:ℕ→Bool×Bool→R):ℕ→State R
  | 0=>initial
  | i+1=>matrix (2^i:R) (weight i) *ᵥ forward weight i

theorem forward_run {R:Type} [CommRing R] (weight:ℕ→Bool×Bool→R) (N:ℕ):
    forward weight N=run N (fun i=>weight i.val):=by
  induction N with
  | zero=>rfl
  | succ N ih=>rw [forward,run,ih];rfl

theorem one (width ell e tableAt data powerAt states:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1) (ed:e.eval v=n+1)
    (m:ℤ→Bool) (state:State (AlgebraWord f (width.eval v) (ell.eval v)))
    (weight:Bool×Bool→AlgebraWord f (width.eval v) (ell.eval v)) (i:ℕ)
    (tablefit:tableAt.eval v+width.eval v*((n+1)*(n+1)*(n+1))≤states.eval v)
    (datafit:data.eval v+4*(i+1)*NativeJetStore.size (width.eval v) (ell.eval v) (n+1)≤states.eval v)
    (powerfit:powerAt.eval v+(i+1)*NativeJetStore.size (width.eval v) (ell.eval v) (n+1)≤states.eval v)
    (current:∀j,rep f hm degree m
      (states.eval v+(4*i+position j)*NativeJetStore.size (width.eval v) (ell.eval v) (n+1)) (state j))
    (weights:∀j,rep f hm degree m
      (data.eval v+(4*i+position j)*NativeJetStore.size (width.eval v) (ell.eval v) (n+1)) (weight j))
    (power:rep f hm degree m (powerAt.eval v+i*NativeJetStore.size (width.eval v) (ell.eval v) (n+1))
      ((2:AlgebraWord f (width.eval v) (ell.eval v))^i))
    (tc:tableHolds m (n+1) (tableAt.eval v) (table (n:=n) f (width.eval v))):
    let result:=rows 0 m ((body width ell e tableAt data powerAt states).rows (extend v i))
    (∀j:ℕ,j < states.eval v → result j=m j) ∧
      ∀j,rep f hm degree result
        (states.eval v+(4*(i+1)+position j)*NativeJetStore.size (width.eval v) (ell.eval v) (n+1))
        ((matrix (2^i) weight *ᵥ state) j):=by
  let W:=width.eval v;let E:=n+1;let S:=NativeJetStore.size W (ell.eval v) E
  let idx:Term (k+1):=.var (Fin.last k)
  let key:=keys width.up ell.up e.up data.up powerAt.up states.up idx
  let dst:=bank states.up width.up ell.up e.up (idx.plus (.constant 1))
  have dest:dst.eval (extend v i)=states.eval v+4*(i+1)*S:=by
    simp only [dst,bank,idx,Term.plus,Term.times_value,Term.eval,Bin.eval,NativeJetExpression.size_value,
      Term.lifted,extend,Fin.lastCases_last,ed,S,W,E]
  have place (j:Register):position j<4:=by rcases j with ⟨c,b⟩;cases c <;>cases b <;>decide
  have keyvalue (j:Cell):(key j).eval (extend v i)=match j with
      | .inl u=>states.eval v+(4*i+position u)*S
      | .inr (.inl u)=>data.eval v+(4*i+position u)*S
      | .inr (.inr _)=>powerAt.eval v+i*S:=by
    cases j with
    | inl u=>simp only [key,keys,Sum.elim_inl,offset_value,bank,idx,Term.plus,Term.times_value,Term.eval,Bin.eval,
        NativeJetExpression.size_value,Term.lifted,extend,Fin.lastCases_last,ed,S,W,E];ring
    | inr u=>cases u with
      | inl u=>simp only [key,keys,Sum.elim_inr,Sum.elim_inl,offset_value,weightBank,bank,idx,Term.plus,Term.times_value,
          Term.eval,Bin.eval,NativeJetExpression.size_value,Term.lifted,extend,Fin.lastCases_last,ed,S,W,E];ring
      | inr u=>simp only [key,keys,Sum.elim_inr,powerBank,idx,Term.plus,Term.times_value,Term.eval,Bin.eval,
          NativeJetExpression.size_value,Term.lifted,extend,Fin.lastCases_last,ed,S,W,E]
  have fit:∀j,(key j).eval (extend v i)+S≤dst.eval (extend v i):=by
    intro j
    rw [keyvalue,dest]
    cases j with
    | inl u=>have hu:=place u;nlinarith
    | inr u=>cases u with
      | inl u=>have hu:=place u;change data.eval v+4*(i+1)*S≤states.eval v at datafit;nlinarith
      | inr u=>change powerAt.eval v+(i+1)*S≤states.eval v at powerfit;nlinarith
  have seed:∀j,rep f hm degree m ((key j).eval (extend v i)) (inputs (2^i) weight state j):=by
    intro j
    rw [keyvalue]
    cases j with
    | inl u=>exact current u
    | inr u=>cases u with
      | inl u=>exact weights u
      | inr u=>exact power
  have execute:=array_value width.up ell.up e.up tableAt.up key dst (extend v i) f hm degree
  rw [Term.lifted width v i,Term.lifted ell v i] at execute
  simp only [Term.lifted] at execute
  have result_:=execute ed m (2^i) weight state
    (by simpa only [S,W,E] using fit)
    (by rw [dest];exact tablefit.trans (Nat.le_add_right _ _)) seed tc 4
  refine ⟨fun j hj=>result_.1 j (by rw [dest];omega),?_⟩
  intro j
  have val:=result_.2 (position j) (place j)
  have same:coordinate (position j)=j:=by rcases j with ⟨c,b⟩;cases c <;>cases b <;>decide
  rw [same,offset_value,Term.lifted,Term.lifted,Term.lifted,ed,dest] at val
  have addr:states.eval v+4*(i+1)*S+position j*S=states.eval v+(4*(i+1)+position j)*S:=by ring
  rw [addr] at val
  exact val

end Paper7.NativeBarrierCarry
#print axioms Paper7.NativeBarrierCarry.one
