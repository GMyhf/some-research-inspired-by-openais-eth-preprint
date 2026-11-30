import Paper7.NativeMersenneSamples

/-! Fixed arithmetic programs can iterate a public original grid
coordinate. Each primitive compiles to the full Boolean row code for
the specified original Cauchy or ring operation. -/
noncomputable section
namespace Paper7.NativeMersenne.Machine
open FinitePrecision NativeBinary NativeCauchy PermissionJetRingRegisters PermissionJetProductCell Polynomial
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open scoped Polynomial

structure Dims where
  w:ℕ
  ell:ℕ
  e:ℕ
  L:ℕ
  center:ℕ
  t:ℕ
  table:ℕ
  base:ℕ

def Slots.at_ (S:Slots k) (v:Fin k→ℕ):Dims:=
  ⟨S.w.eval v,S.ell.eval v,S.e.eval v,S.L.eval v,S.center.eval v,S.t.eval v,S.table.eval v,S.base.eval v⟩

theorem lifted (S:Slots k) (v:Fin k→ℕ) (i:ℕ):S.up.at_ (extend v i)=S.at_ v:=by
  simp only [Slots.up,Slots.at_,Term.lifted]

inductive Script : ℕ→Type where
  | arith (op:Arithmetic) (x y:Ref) (out:Reg):Script k
  | probe (o:Term k) (out:Reg):Script k
  | mode (o b:Term k) (out:Reg):Script k
  | seq (a b:Script k):Script k
  | each (n:Term k) (body:Script (k+1)):Script k
  | branch (x y:Term k) (a b:Script k):Script k

def Script.code : {k:ℕ}→Script k→Slots k→Family k
  | _,.arith op x y out,S=>arithmetic S op x y out
  | _,.probe o out,S=>sample S o out
  | _,.mode o b out,S=>coefficient S o b out
  | _,.seq a b,S=>.seq (a.code S) (b.code S)
  | _,.each n body,S=>.each n (body.code S.up)
  | _,.branch x y a b,S=>.branch x y (a.code S) (b.code S)

def fetch {A:Type*} [One A] (r:Reg→A):Ref→A
  | none=>1
  | some i=>r i

def Script.eval {A:Type} [CommRing A] {p:ℕ} (C T:Word p):{k:ℕ}→Script k→(Fin k→ℕ)→(Reg→A)→(Reg→A)
  | _,.arith op x y d,_,r=>Function.update r d (value op (fetch r x) (fetch r y))
  | _,.probe o d,v,r=>Function.update r d (NativeCauchy.probe A C T ((o.eval v:ℕ):Word p) 1)
  | _,.mode o b d,v,r=>Function.update r d (NativeCauchy.mode C T ((o.eval v:ℕ):Word p) 2 (b.eval v) 1)
  | _,.seq a b,v,r=>b.eval C T v (a.eval C T v r)
  | _,.each n body,v,r=>(List.range (n.eval v)).foldl (fun acc j=>body.eval C T (extend v j) acc) r
  | _,.branch x y a b,v,r=>if x.eval v=y.eval v then a.eval C T v r else b.eval C T v r

def Script.valid (p t:ℕ):{k:ℕ}→Script k→(Fin k→ℕ)→Prop
  | _,.arith ..,_=>True
  | _,.probe o _,v=>o.eval v<2^p
  | _,.mode o _ _,v=>o.eval v<2^p ∧ t≠o.eval v
  | _,.seq a b,v=>a.valid p t v ∧ b.valid p t v
  | _,.each n body,v=>∀i<n.eval v,body.valid p t (extend v i)
  | _,.branch x y a b,v=>if x.eval v=y.eval v then a.valid p t v else b.valid p t v

def tracked {A:Type*} (r:Reg→A) (i:Reg):Option A:=some (r i)
theorem tracked_update {A:Type*} (r:Reg→A) (d:Reg) (x:A):
    tracked (Function.update r d x)=Function.update (tracked r) d (some x):=by
  funext j;by_cases same:j=d
  · subst j;simp only [tracked,Function.update_self]
  · simp only [tracked,Function.update_of_ne same]

theorem read_tracked {A:Type*} [One A] (r:Reg→A) (j:Ref):read (tracked r) j=some (fetch r j):=by cases j <;> rfl

theorem sequence {A:Type*} (I:(ℤ→Bool)→A→Prop) (body:ℕ→List Row) (step:ℕ→A→A)
    (xs:List ℕ) (m:ℤ→Bool) (a:A) (init:I m a)
    (ok:∀j∈xs,∀u r,I u r → I (rows 0 u (body j)) (step j r)):
    I (rows 0 m (xs.flatMap body)) (xs.foldl (fun z j=>step j z) a):=by
  induction xs generalizing m a with
  | nil=>exact init
  | cons j js ih=>
    simp only [List.flatMap_cons,rows_append,List.foldl_cons]
    exact ih _ _ (ok j List.mem_cons_self _ _ init) (fun i hi=>ok i (List.mem_cons_of_mem _ hi))

end Paper7.NativeMersenne.Machine
#print axioms Paper7.NativeMersenne.Machine.sequence
