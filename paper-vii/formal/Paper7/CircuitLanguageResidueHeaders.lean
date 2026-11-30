import Paper7.CircuitLanguageResiduePositions
import Paper7.CircuitLanguageResidueSlices
import Paper7.NativeBinaryView

/-! Actual equality tests for each unary run and its terminating zero.
All five headers on the source tape are tested, including the boundary
between the true query and the auxiliary certificate. -/
namespace Paper7.CircuitLanguages.Preparation.ResidueHeaders
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
open ResiduePositions ResidueVerdict

def Header (raw : ℤ→Bool) (a n : ℕ):Prop:=view raw a (n+1)=Fields.unary n
instance (raw : ℤ→Bool) (a n : ℕ) : Decidable (Header raw a n):=inferInstanceAs (Decidable (_ = _))
theorem spec (raw : ℤ→Bool) (a n : ℕ) :
    Header raw a n ↔ (∀i<n,raw (a+i:ℕ)=true) ∧ raw (a+n:ℕ)=false:=by
  unfold Header;rw [view_append]
  change view raw a n++[raw (a+n:ℕ)]=List.replicate n true++[false]↔_
  have eq : view raw a n=List.replicate n true ↔ ∀i<n,raw (a+i:ℕ)=true:=by
    rw [view_ofFn,←List.ofFn_const,List.ofFn_inj]
    constructor
    · intro f i hi;exact congrFun f ⟨i,hi⟩
    · intro f;funext i;exact f i i.isLt
  constructor
  · intro hit
    obtain ⟨first,last_⟩:=List.append_inj' hit rfl
    exact ⟨eq.mp first,(List.cons.inj last_).1⟩
  · rintro ⟨first,last_⟩;rw [eq.mpr first,last_]

def header (a n : Term k):Formula k:=
  Formula.binary (· && ·) (every n (.bit (a.up.plus (ResidueSlices.index k)))) (Formula.same false (.bit (a.plus n)))
theorem header_iff (a n : Term k) (v : Fin k→ℕ) (raw : ℤ→Bool) :
    (header a n).value v raw=true ↔ Header raw (a.eval v) (n.eval v):=by
  simp only [header,Formula.binary_value,Bool.and_eq_true,every_iff,UniformTableau.bit_value,Formula.same_value,
    Term.plus,Term.eval,Bin.eval,Term.lifted,ResidueSlices.index,extend,Fin.lastCases_last,decide_eq_true_eq,spec]
theorem header_safe (a n : Term k) (v : Fin k→ℕ) (N : ℕ) (inside : a.eval v+n.eval v<N) :
    (header a n).safe v N:=by
  constructor
  · apply every_safe;intro j h
    change (a.up.plus (ResidueSlices.index k)).eval (extend v j)<N
    simp only [Term.plus,Term.eval,Bin.eval,Term.lifted,ResidueSlices.index,extend,Fin.lastCases_last];omega
  · exact same_safe _ _ _ _ inside

def tags (s : Shape (Term k)) (w : Term k):Formula k:=Formula.allOf ((heads (.constant 0) s (terms s w)).map (fun p=>header p.1 p.2))
def flag (raw : ℤ→Bool) (s : Shape ℕ) (w : ℕ):Bool:=(heads 0 s (at_ s w)).all (fun p=>decide (Header raw p.1 p.2))
theorem flags (s : Shape (Term k)) (w : Term k) (v : Fin k→ℕ) (raw : ℤ→Bool) :
    (tags s w).value v raw=flag raw (s.values v) (w.eval v):=by
  have one (a n : Term k) : (header a n).value v raw=decide (Header raw (a.eval v) (n.eval v)):=by
    apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq];exact header_iff .. 
  simp only [tags,Formula.all_value,flag,heads,List.map_cons,List.map_nil,List.all_cons,List.all_nil,one]
  rfl

theorem safe (s : Shape (Term k)) (w : Term k) (v : Fin k→ℕ) (N : ℕ) (cap : (terms s w).end_.eval v≤N) :
    (tags s w).safe v N:=by
  apply (Formula.all_safe ..).mpr;intro f in_
  obtain ⟨p,h,rfl⟩:=List.mem_map.mp in_
  apply header_safe
  have eq:(p.1.eval v,p.2.eval v)∈heads 0 (s.values v) (at_ (s.values v) (w.eval v)):=by
    change (p.1.eval v,p.2.eval v)∈(heads (.constant 0) s (terms s w)).map (fun x=>(x.1.eval v,x.2.eval v))
    exact List.mem_map.mpr ⟨p,h,rfl⟩
  exact (fits (s.values v) (w.eval v) N cap).1 _ eq
end Paper7.CircuitLanguages.Preparation.ResidueHeaders
#print axioms Paper7.CircuitLanguages.Preparation.ResidueHeaders.flags

