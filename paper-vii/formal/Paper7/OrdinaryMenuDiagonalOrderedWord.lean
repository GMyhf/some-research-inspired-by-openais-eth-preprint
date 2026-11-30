import Paper7.OrdinaryMenuDiagonalPrintedProbe
import Paper7.OrdinaryMenuOrderedSurface

/-! One graph-dependent pair of layouts for the entire chronological sign
family at a fixed public order. Both original old literal addresses and
all appended signed-unit names are fixed before the signs are supplied. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.Chronological
open NativeNetwork DefinitionalCNF CNFCloning OrdinaryPermissions SourceFormula
open GlobalParityCompleteHost GlobalParitySignedModels HCPermissions OrdinaryMenuPublic
open FinitePrecision Literal
open scoped Classical
attribute [local irreducible] GlobalParityCompleteHost.form GlobalParitySignedHost.raw OrderedExtents.Input.F

def shape (d:ℕ):OrderedExtents.Input:=⟨d,fun _=>true⟩
abbrev signs (d K:ℕ):=Pin (PermanentEncoding.Edge (HCSwitch.loopless (d+1))) K→Bool
def dimension (d:ℕ):=Schedule.dim (records_ (shape d).F) (incidences_ (shape d).F)
private def addressOrder {X:Type} (F:CNF X):Order (Position F):=
  (Order.fin F.length).sig (fun c=>Order.fin F[c].length)
def layout (d k:ℕ) (active:dimension d=k+2):Geometry (Fin (shape d).n):=
  Geometry.named (shape d).F k active (addressOrder (shape d).F)

private def read {X:Type} [Fintype X] (F:CNF X) (k:ℕ) (on_:Schedule.dim (records_ F) (incidences_ F)=k+2)
    (G:CNF X) (eq_:incidences F=incidences G):Bool:=
  let H:=Geometry.named F k on_ (addressOrder F)
  (H.postedWord G eq_ (Fintype.card X+H.units)).val.testBit 0
private theorem read_value {X:Type} [Fintype X] (F:CNF X) (k:ℕ) (on_:Schedule.dim (records_ F) (incidences_ F)=k+2)
    (G:CNF X) (eq_:incidences F=incidences G):read F k on_ G eq_=(Nat.card (model G)).testBit 0:=
  (Geometry.named F k on_ (addressOrder F)).postedBit G eq_

private theorem records (d:ℕ):records_ (shape d).F=(shape d).records:=by
  rw [Literal.old_size]
  exact congrArg (·+(shape d).F.length) (Fintype.card_fin _)

theorem exact_dimension (d:ℕ):dimension d=2*((2*(shape d).level)/131072):=by
  unfold dimension Schedule.dim Schedule.lam
  rw [records,show incidences_ (shape d).F=(shape d).sites from PhysicalCells.positions _]
  rfl

private theorem two_le_pow (n:ℕ) (positive:0<n):2≤2^n:=
  (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by decide:0<2) positive)

private theorem clog_lower {e x:ℕ} (h:2^e≤x):e≤Nat.clog 2 x:=
  (Nat.clog_pow 2 e (by decide:1<2)).symm.le.trans (Nat.clog_mono_right 2 h)

theorem active (d:ℕ) (many:2^65536≤d+1):2≤dimension d:=by
  have large:2≤(shape d).N:=(two_le_pow 65536 (by decide)).trans many
  have bits:=clog_lower many
  have low:65536≤(shape d).level:=bits.trans ((shape d).lower_clock large)
  clear many bits large
  rw [exact_dimension]
  omega

def lifted {d K:ℕ} (clock:K=PhysicalCells.printedK (d+1)) (s:signs d K):signs d (PhysicalCells.printedK (d+1)):=by
  subst K
  exact s

def posted (d k K:ℕ) (on_:dimension d=k+2) (clock:K=PhysicalCells.printedK (d+1)) (s:signs d K):Bool:=
  read (shape d).F k on_ (OrderedSurface.Input.surface (shape d) (lifted clock s)) (OrderedSurface.Input.same (shape d) (lifted clock s))

theorem value (d k K:ℕ) (on_:dimension d=k+2) (clock:K=PhysicalCells.printedK (d+1)) (s:signs d K):
    posted d k K on_ clock s=(Nat.card (model (form d (w d) K s))).testBit 0:=by
  subst K
  let t:=lifted (d:=d) rfl s
  exact (read_value (shape d).F k on_ (OrderedSurface.Input.surface (shape d) t) (OrderedSurface.Input.same (shape d) t)).trans
    (congrArg (fun n:ℕ=>n.testBit 0) (OrderedSurface.Input.models (shape d) t))

end Paper7.OrdinaryMenuDiagonal.Chronological
#print axioms Paper7.OrdinaryMenuDiagonal.Chronological.exact_dimension
#print axioms Paper7.OrdinaryMenuDiagonal.Chronological.active
#print axioms Paper7.OrdinaryMenuDiagonal.Chronological.value
