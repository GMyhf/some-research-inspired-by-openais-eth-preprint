import CertifiedCloneOrder

namespace Paper7.DiagonalFrontend.FullCloneCertificate
open ChronologicalClone CertifiedCloneOrder
open NativeSeatCoordinates (LiteralRecord oldRecords)

/-- Chosen ordering within each occurrence fiber, and separately the
chosen global order of clone-carrier variables used to number cycle rows. -/
structure Certificate where
  fibers : List Nat
  carrier : List Nat
  deriving Repr, DecidableEq

def accepted (n : Nat) (F : Raw) (cert : Certificate) : Bool :=
  legal (oldRecords F).length cert.fibers &&
    legal (n+(oldRecords F).length) cert.carrier

theorem accepted_iff (n : Nat) (F : Raw) (cert : Certificate) :
    accepted n F cert=true ↔
      legal (oldRecords F).length cert.fibers=true ∧
      legal (n+(oldRecords F).length) cert.carrier=true := by simp [accepted]

def owner (n : Nat) (rs : List LiteralRecord) (id : Nat) : Nat :=
  if id<n then id else (rs[id-n]?).elim 0 (·.variableId)

def cycleRow (n c : Nat) (rs : List LiteralRecord) (cert : Certificate)
    (id i : Nat) : List (Nat×Nat×Bool) :=
  let v := owner n rs id
  [(id,c+i,false),(next n v (fiber rs cert.fibers v) id,c+i,true)]

def selectedRows (n : Nat) (F : Raw) (cert : Certificate) :=
  let rs := oldRecords F
  originalRows n rs ++ cert.carrier.zipIdx.flatMap
    (fun (id,i)=>cycleRow n F.length rs cert id i)

def print (n : Nat) (F : Raw) (s d p : Nat) (raw : List Bool)
    (cert : Certificate) : Option (List Bool) :=
  if accepted n F cert then
    let cv := n+(oldRecords F).length
    let rows := selectedRows n F cert
    some (CompactGraphRows.source
      (CompactQuery.tuple (CompactQuery.fields n F s d p))
      (CompactGraphRows.geometry cv (CompactQuery.width (cv+(F.length+cv)))
        (CompactQuery.width (1+rows.length)) rows) raw)
  else none

theorem print_exact (n : Nat) (F : Raw) (s d p : Nat) (raw : List Bool)
    (a b : Certificate) (ha : accepted n F a=true) (hb : accepted n F b=true)
    (hc : a.carrier=b.carrier)
    (hf : ∀ v, fiber (oldRecords F) a.fibers v=fiber (oldRecords F) b.fibers v) :
    print n F s d p raw a=print n F s d p raw b := by
  simp only [print,ha,hb,if_true,selectedRows,hc]
  have body : (fun (x : Nat×Nat)=>cycleRow n F.length (oldRecords F) a x.1 x.2) =
      (fun x=>cycleRow n F.length (oldRecords F) b x.1 x.2) := by
    funext x
    simp only [cycleRow,hf]
  rw [body]

-- Same complete fiber set, same fiber order, same counts, valid but
-- altered carrier order changes the ordered rows and emitted bytes.
def f : Raw := [[(0,true)]]
def c₀ : Certificate := ⟨[0],[0,1]⟩
def c₁ : Certificate := ⟨[0],[1,0]⟩
set_option maxRecDepth 8192 in
theorem byte_order_regression :
    accepted 1 f c₀=true ∧ accepted 1 f c₁=true ∧
    print 1 f 1 1 2 [false,true] c₀ ≠ print 1 f 1 1 2 [false,true] c₁ := by decide

#print axioms accepted_iff
#print axioms print_exact
#print axioms byte_order_regression
end Paper7.DiagonalFrontend.FullCloneCertificate
