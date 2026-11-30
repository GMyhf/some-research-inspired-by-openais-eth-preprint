import Paper7.WordClassMutableExecution
import Paper7.WordMultiTapeUniformTableau

/-! The mutable row source of the classical tableau respects its published
arena. This reconciles the actual RAM row semantics with every output
tape position of a fixed ordinary transducer. -/
noncomputable section
namespace Paper7.WordClass.Physical.Tableau
open WordSimulation WordSimulation.MultiTape Interpreter BooleanTree UniformTableau
open CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def N:Term 2:=.var 0
def T:Term 2:=.var 1
def env (n t:ℕ):Fin 2→ℕ:=![n,t]
def schema (D:Decider):=UniformTableau.program D.machine D.control N T
def storage (D:Decider):=memWidth D.machine D.control N T
def arena (D:Decider) (n t:ℕ):=(storage D).eval (env n t)
def raw (D:Decider) (n t:ℕ):=(schema D).rows (env n t)

theorem schema_inside (c:Schema k) (v:Fin k→ℕ) (t:Term k) (base:ℕ)
    (addresses:(c.tasks v).map Assignment.dst=List.range' base (c.tasks v).length)
    (back:∀a∈c.tasks v,a.expr.above a.dst) (end_:base+(c.tasks v).length≤t.eval v) :
    Flat.Inside (t.eval v+c.height) ((c.compile t).rows v):=by
  rw [c.emits]
  intro r hr
  obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp hr
  have member:=List.mem_map_of_mem (f:=Assignment.dst) ha
  rw [addresses,List.mem_range'_1] at member
  have lo:a.dst<t.eval v:=by omega
  exact a.bounded (t.eval v) c.height ⟨lo,a.expr.increase lo.le (back a ha)⟩ (c.bounded v a ha) r h

theorem allocated (D:Decider) (n t:ℕ):n≤arena D n t := by
  have end_:=ends_at D.machine D.control N T (env n t)
  change n+_=_ at end_
  change n≤(scratch D.q D.k N T).eval (env n t)+_
  omega

theorem inside (D:Decider) (n t:ℕ):Flat.Inside (arena D n t) (raw D n t):=by
  let v:=env n t
  let c:=UniformTableau.source D.machine D.control N T
  have checked:=source_checked D.machine D.control N T v (fun _=>false)
  have ordered:(c.tasks v).map Assignment.dst=List.range' (N.eval v) (c.tasks v).length:=by rw [all_length];exact all_ranges ..
  exact schema_inside c v (scratch D.q D.k N T) (N.eval v) ordered (fun a h=>(checked a h).1)
    (ends_at D.machine D.control N T v).le

def W (n t:ℕ):=windowSize n t
def base (D:Decider) (n t:ℕ):=rowBase n t D.q D.k 2 (W n t)
def position_ (D:Decider) (o:Fin D.k) (n t j:ℕ):=laneLoc D.q (base D n t) (W n t) (.inr (o,(0:Fin 2))) (t+j)
def column (D:Decider) (o:Fin D.k) (n t j:ℕ) (bound:j<n+t+1):Col D.q D.k 2 (W n t):=
  .inr (.inr (o,(0:Fin 2)),⟨t+j,by dsimp [W,windowSize];omega⟩)

theorem legal_position (D:Decider) (o:Fin D.k) (n t j:ℕ) (bound:j<n+t+1):position_ D o n t j<arena D n t:=by
  let c:=column D o n t j bound
  have lim:=col_lt (base D n t) (W n t) c
  have h : position_ D o n t j<(scratch D.q D.k N T).eval (env n t):=by
    simp only [scratch,Term.plus,Term.eval,Bin.eval,base_value,cell_count,window_value]
    exact lim
  exact h.trans_le (Nat.le_add_right ..)

theorem output_bit (D:Decider) (o:Fin D.k) (x:Fin n→Bool) (t j:ℕ) (bound:j<n+t+1):
    rows 0 (Flat.external x) (raw D n t) (position_ D o n t j)=
      (MultiTape.run D.machine (D.initial ⟨n,x⟩) t).tape o (j:ℕ) 0:=by
  let c:=column D o n t j bound
  obtain ⟨i,at_,value⟩:=final_bits D.machine D.control N T (env n t) x c
  have index:i.val=position_ D o n t j:=at_
  have actual:=congrFun (RelativeSSA.original (arena D n t) (raw D n t) (Flat.external x) (inside D n t)) i
  have read_:=actual.symm.trans value
  have pos:position (-(t:ℤ)) (⟨t+j,by dsimp [W,windowSize];omega⟩:Fin (W n t))=(j:ℕ):=by
    simp [position]
  rw [←index]
  apply read_.trans
  change (MultiTape.run D.machine (D.initial ⟨n,x⟩) t).tape o
    (position (-(t:ℤ)) (⟨t+j,by dsimp [W,windowSize];omega⟩:Fin (W n t))) 0=_
  rw [pos]

end Paper7.WordClass.Physical.Tableau
#print axioms Paper7.WordClass.Physical.Tableau.output_bit
