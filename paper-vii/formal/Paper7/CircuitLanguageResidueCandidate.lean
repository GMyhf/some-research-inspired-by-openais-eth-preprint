import Paper7.CircuitLanguageResidueHeaders
import Paper7.CircuitLanguageResidueDeclared
import Paper7.CircuitLanguageResidueRawArithmetic
import Paper7.CircuitLanguageResidueInnerVerifier

/-! One candidate layout is checked by the ordinary input-header tests,
numeric length comparison, four raw-word arithmetic tests, and the
original prover's true clock. Failing public bounds reject immediately. -/
namespace Paper7.CircuitLanguages.Preparation.ResidueCandidate
open ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open ResiduePositions ResidueVerdict

def arithmetic (s : Shape (Term j)) (l : Layout (Term j)) (N b : Term j):Family j:=
  ResidueRaw.code (.block l.bv s.b) (.block l.z s.n) (.block l.cv s.c) (.block l.y s.n) N b

def arithmeticBit (s : Shape ℕ) (l : Layout ℕ) (raw : ℤ→Bool):Bool:=
  let p:=ResidueSlices.number raw l.bv s.b
  let z:=ResidueSlices.number raw l.z s.n
  let r:=ResidueSlices.number raw l.cv s.c
  let y:=ResidueSlices.number raw l.y s.n
  decide (1<p ∧ r<p ∧ p*z+r=y)

def tests (V : Verifier) (s : Shape (Term j)) (w N b : Term j):Family j:=
  let l:=terms s w
  let a:=next b
  let c:=next a
  let e:=next c
  both b ((ResidueHeaders.tags s w).source b)
    (both a (ResidueDeclared.code N s.n l.av s.a a)
      (both c (arithmetic s l N c) (ResidueInner.code V s.n w l.y l.cert e)))

def bits (V : Verifier) (s : Shape ℕ) (w : ℕ) (raw : ℤ→Bool):Bool:=
  let l:=at_ s w
  ResidueHeaders.flag raw s w && (decide (ResidueSlices.number raw l.av s.a=s.n) &&
    (arithmeticBit s l raw && ResidueInner.answer V raw s.n w l.y l.cert))

theorem packed (V : Verifier) (s : Shape (Term j)) (w N b : Term j) (v : Fin j→ℕ) (raw : ℤ→Bool)
    (cap : (terms s w).end_.eval v≤N.eval v) (fit : N.eval v≤b.eval v) :
    Works (N.eval v) (tests V s w N b) b v raw (bits V (s.values v) (w.eval v) raw):=by
  let q:=s.values v
  let L:=at_ q (w.eval v)
  let l:=terms s w
  let a:=next b
  let c:=next a
  let e:=next c
  obtain ⟨_,av,pv,rv,yv,zv,sv,nv⟩:=fits q (w.eval v) (N.eval v) cap
  have fa : N.eval v≤a.eval v:=fit.trans (Nat.le_add_right ..)
  have fc : N.eval v≤c.eval v:=fa.trans (Nat.le_add_right ..)
  have fe : N.eval v≤e.eval v:=fc.trans (Nat.le_add_right ..)
  apply conjunction _ b v raw fit
  · rw [←ResidueHeaders.flags s w v raw];apply formula _ _ _ _ _ (ResidueHeaders.safe s w v _ cap) fit
  · apply conjunction _ a v raw fa
    · exact ResidueDeclared.result N s.n l.av s.a a v raw av nv fa
    · apply conjunction _ c v raw fc
      · apply ResidueRaw.result _ _ _ _ _ _ _ _ fc
        have word_ (x h : Term j) (in_ : x.eval v+h.eval v≤N.eval v) :
          (ResidueOperands.Field.block x h).valid v (N.eval v) ∧ (ResidueOperands.Field.block x h).value v raw<2^(N.eval v):=
          ⟨in_,(FiniteThreshold.number_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩
        intro f mem;simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl|rfl|rfl|rfl
        · exact word_ l.bv s.b pv
        · exact word_ l.z s.n zv
        · exact word_ l.cv s.c rv
        · exact word_ l.y s.n yv
      · exact ResidueInner.original V s.n w l.y l.cert e v raw _ yv sv fe

def candidate (V : Verifier) (c e k : ℕ) (s : Shape (Term j)) (N b : Term j):Family j:=
  let w:=certWidth c e s.n
  let bad:=put b false
  .branch ((terms s w).end_.minus N) (.constant 0)
    (.branch (s.n.minus (UniformTableau.Fixed.power s.d k)) (.constant 0) (tests V s w N b) bad) bad

def valid (V : Verifier) (c e k : ℕ) (s : Shape ℕ) (N : ℕ) (raw : ℤ→Bool):Bool:=
  let w:=c*(s.n+1)^e
  if (at_ s w).end_≤N ∧ s.n≤s.d^k then bits V s w raw else false

theorem tested (V : Verifier) (c e k : ℕ) (s : Shape (Term j)) (N b : Term j) (v : Fin j→ℕ) (raw : ℤ→Bool)
    (fit : N.eval v≤b.eval v) :
    Works (N.eval v) (candidate V c e k s N b) b v raw (valid V c e k (s.values v) (N.eval v) raw):=by
  let w:=certWidth c e s.n
  let q:=s.values v
  have width : w.eval v=c*(q.n+1)^e:=cert_value .. 
  have boundary:(terms s w).end_.eval v=(at_ q (c*(q.n+1)^e)).end_:=by rw [←width];rfl
  intro m data
  simp only [candidate,Family.rows,Term.minus,Term.eval,Bin.eval,Nat.sub_eq_zero_iff_le,UniformTableau.Fixed.power_value]
  by_cases end_:(terms s w).end_.eval v≤N.eval v
  · rw [if_pos end_]
    by_cases size:s.n.eval v≤(s.d.eval v)^k
    · rw [if_pos size]
      have z:=packed V s w N b v raw end_ fit m data
      have gate : (at_ q (c*(q.n+1)^e)).end_≤N.eval v∧q.n≤q.d^k:=⟨boundary ▸ end_,size⟩
      have ok : valid V c e k q (N.eval v) raw = bits V q (w.eval v) raw:=by
        change (if (at_ q (c*(q.n+1)^e)).end_≤N.eval v ∧ q.n≤q.d^k then _ else false)=_
        rw [if_pos gate,width]
      rw [ok];exact z
    · rw [if_neg size];have bad : ¬((at_ q (c*(q.n+1)^e)).end_≤N.eval v∧q.n≤q.d^k):=fun h=>size h.2
      have no : valid V c e k q (N.eval v) raw=false:=if_neg bad
      rw [no];exact constant (N.eval v) b v raw false m data
  · rw [if_neg end_];have bad : ¬((at_ q (c*(q.n+1)^e)).end_≤N.eval v∧q.n≤q.d^k):=fun h=>end_ (boundary.symm ▸ h.1)
    have no : valid V c e k q (N.eval v) raw=false:=if_neg bad
    rw [no];exact constant (N.eval v) b v raw false m data

end Paper7.CircuitLanguages.Preparation.ResidueCandidate
#print axioms Paper7.CircuitLanguages.Preparation.ResidueCandidate.tested

