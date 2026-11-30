import Paper7.AlgebraPermissionExposedEnvelopeFields

/-! An ordinary row machine searches the actual unary delimiter and
both compact binary dimensions at their measured source offsets.
Guarded continuations may overwrite every original field. -/
namespace Paper7.PermissionExposedEnvelopeMeasure
open NativeBinary DefinitionalCNF PermissionIndexedFile PermissionBareHeader PermissionExposedReplySlice
  PermissionExposedEnvelopeFields WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  CircuitLanguages.Preparation ResidueSlices

def space (limit a keep:Term k):=(keep.plus a).plus (limit.plus (.constant 1))
def scan (F:Family (k+1)) (limit a keep:Term k):Family k:=
  NativeOneHotParameter.code F (limit.plus (.constant 1)) (space limit a keep) (test a.up (index k))
theorem chosen (F:Family (k+1)) (limit a keep:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (b:ℕ)
    (fits:b≤limit.eval v) (header:Head m (a.eval v) b):
    agree (keep.eval v) (rows 0 m ((scan F limit a keep).rows v)) (rows 0 m (F.rows (extend v b))):=by
  have fence:=NativeFieldChoice.live_bound F (limit.plus (.constant 1)) (space limit a keep) v
  change keep.eval v+a.eval v+(limit.eval v+1)<(NativeOneHotParameter.flagBase F (limit.plus (.constant 1)) (space limit a keep)).eval v at fence
  have sel:=NativeOneHotParameter.chosen F (limit.plus (.constant 1)) (space limit a keep) (test a.up (index k)) v m b
    (by change b<limit.eval v+1;omega) (by
      intro j hj;change j<limit.eval v+1 at hj;apply safe;rw [Term.lifted,index_eval];omega) (by
      intro j _;apply Bool.eq_iff_iff.mpr;rw [PermissionExposedReplySlice.tested,Term.lifted,index_eval,decide_eq_true_eq]
      exact ⟨fun h=>unique h header,fun eq=>eq ▸ header⟩)
  exact fun i hi=>sel i (by omega)

def Z:Term 1:=.var 0
def L:Term 2:=index 1
def off:Term 2:=L.plus (.constant 1)
def B:Term 3:=index 2
def nums:Term 3:=off.up.plus (B.plus (.constant 1))
def readRows (F:Family 5) (keep:Term 1):Family 4:=
  NativePaddedParameter.code F Z.up.up.up (nums.up.plus B.up) B.up keep.up.up.up
def readVars (F:Family 5) (keep:Term 1):Family 3:=
  NativePaddedParameter.code (readRows F keep) Z.up.up nums B keep.up.up
def readWidth (F:Family 5) (keep:Term 1):Family 2:=scan (readVars F keep) Z.up off keep.up
def program (F:Family 5) (keep:Term 1):Family 1:=scan (readWidth F keep) Z (.constant 0) keep

def dim {n:ℕ} (A:CNF (Fin n)) (ys:List Bool):Fin 5→ℕ:=
  extend (extend (extend (extend (fun _:Fin 1=>(wrap A ys).length) (write A).length) (width n A.length)) n) A.length

theorem recovered {n:ℕ} (A:CNF (Fin n)) (ys:List Bool) (F:Family 5) (keep:Term 1) (vars:n≤(wrap A ys).length):
    let v:Fin 1→ℕ:=fun _=>(wrap A ys).length
    let m:=memory (wrap A ys)
    agree (keep.eval v) (rows 0 m ((program F keep).rows v)) (rows 0 m (F.rows (dim A ys))):=by
  let size:=(wrap A ys).length;let len:=(write A).length;let bits:=width n A.length;let m:=memory (wrap A ys)
  let v:Fin 1→ℕ:=fun _=>size;let v1:=extend v len;let v2:=extend v1 bits;let v3:=extend v2 n
  have init:=measured A ys;dsimp only at init
  have bytes:len≤size:=by dsimp only [len,size];rw [PermissionExposedEnvelopeFields.size];omega
  have lim:=PermissionBareHeader.limits A
  have chosenL:=chosen (readWidth F keep) Z (.constant 0) keep v m len bytes init.1
  have chosenB:=chosen (readVars F keep) Z.up off keep.up v1 m bits (lim.1.le.trans bytes) init.2.1
  have chosenV:=NativePaddedParameter.selected (readRows F keep) Z.up.up nums B keep.up.up v2 m n vars init.2.2.1
  have chosenR:=NativePaddedParameter.selected F Z.up.up.up (nums.up.plus B.up) B.up keep.up.up.up v3 m A.length (lim.2.trans bytes) init.2.2.2
  have fenceV:=NativeFieldChoice.live_bound (readRows F keep) (NativePaddedParameter.count Z.up.up) keep.up.up v2
  have fenceR:=NativeFieldChoice.live_bound F (NativePaddedParameter.count Z.up.up.up) keep.up.up.up v3
  simp only [v3,v2,v1,Term.lifted] at fenceV fenceR
  dsimp only
  intro i hi
  exact (chosenL i hi).trans ((chosenB i (by change i<keep.up.eval v1;rw [Term.lifted];exact hi)).trans
    ((chosenV i (hi.trans fenceV)).trans (chosenR i (hi.trans fenceR))))

#print axioms recovered
end Paper7.PermissionExposedEnvelopeMeasure
