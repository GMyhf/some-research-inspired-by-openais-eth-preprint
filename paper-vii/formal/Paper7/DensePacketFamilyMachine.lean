import Paper7.DensePacketRunningTime
import Paper7.MainUniformClauseRawFile
import Paper7.NativeValueFactorProduct

/-! Multiply every real packet sum at one original probe. A single
additional zero-column packet carries the two vertex scalars and also
covers an empty family. No array of exponentially many masks is kept. -/
noncomputable section
namespace Paper7.DensePacketRing
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open MainUniform MainUniform.SumDispatch NativeDfsActive.Storage NativeValueOracle
open FinitePrecision NativePackets ProductContraction RootProbes NativeCauchy
open scoped BigOperators
attribute [local irreducible] Computes Prints

structure Contents (s w ell : ℕ) where
  rows : ℕ
  cols : ℕ
  row : Fin rows → Bool → Element s w ell
  col : Fin cols → Bool → Element s w ell
  kernel : Fin rows → Fin cols → Element s w ell

def Contents.packet {s w ell} (u : Contents s w ell) : Packet := ⟨s,w,ell,u.rows,u.cols,u.row,u.col,u.kernel⟩

structure Family where
  s : ℕ
  w : ℕ
  ell : ℕ
  n : ℕ
  cap : ℕ
  units : Fin (n+1) → Contents s w ell
  limit : ∀ j, (units j).cols ≤ cap

namespace Family

def one (u : Family) (j : Fin (u.n+1)) := (u.units j).packet
def inputs (u : Family) (j : Fin (u.n+1)) := (u.one j).input.source
def values (u : Family) (j : Fin (u.n+1)) : Element u.s u.w u.ell := (u.one j).evaluated
def bank (u : Family) : Factors.Bank := ⟨u.s,u.w,u.ell,u.n+1,u.values⟩
def ctx (u : Family) := pair u.bank.shape.source (Records.serial (List.ofFn u.inputs))
def source (u : Family) := pair u.ctx (tally (u.n+1))
def gas (u : Family) := 2^u.cap+1
def bytes_ (u : Family) (j : Fin (u.n+1)) := block u.s u.w u.ell (u.values j)
def data (u : Family) := (List.ofFn u.bytes_).flatten
def width_ (u : Family) := u.ell*PermissionModulusSchedule.degree u.s*u.w

private theorem width_small : Small (fun u => (source u).length) width_ := by
  have zid : Prints source (fun u => block u.s u.w u.ell 0) :=
    (copy source).first.first.then_ ((Bare.neutral false).reindex (fun u : Family => u.bank.shape))
  obtain ⟨C,d,h⟩ := zid.size_bound
  exact ⟨C,d,fun u => by simpa only [width_,RingFiles.width] using h u⟩

private theorem data_small : Small (fun u => (source u).length) (fun u => (data u).length) := by
  have cnt : Small (fun u => (source u).length) (fun u => u.n+1) := by
    apply (Small.same _).of_le
    intro u;simp only [source,Product.pair_size,tally,List.length_replicate];omega
  apply (cnt.mul width_small).of_le
  intro u
  have h (l : List (Fin (u.n+1))) : (l.flatMap u.bytes_).length = l.length * u.width_ := by
    induction l with
    | nil => simp
    | cons j l ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,ih,Nat.add_mul,Nat.one_mul]
                     rw [show (u.bytes_ j).length = u.width_ from RingFiles.width ..,Nat.add_comm]
  simpa only [data,List.ofFn_eq_map,←List.flatMap_def,List.length_finRange] using (h (List.finRange (u.n+1))).le

theorem ordinary : Timed source (fun u => block u.s u.w u.ell (∏ k,u.values k)) gas := by
  let ix := Item (fun u : Family => u.n+1)
  let key_ := key ctx (n:=fun u : Family => u.n+1)
  let unit := fun j : ix => j.1.one j.2
  have requested : Prints key_ (fun j => (unit j).input.source) := by
    have c := (copy key_).computes
    exact Capped.totalize (ClausePrefix.Raw.getFin (fun j : ix => j.1.inputs) Sigma.snd c.first.second c.second)
  have local_ : Timed (fun j : ix => (unit j).input.source) (fun j => j.1.bytes_ j.2) (gas ∘ Sigma.fst) := by
    obtain ⟨M,o,C,d,run_⟩ := Packet.ordinary
    refine ⟨M,o,C,d,?_⟩
    intro j
    obtain ⟨t,ht,ok⟩ := run_ (unit j)
    exact ⟨t,ht.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.pow_le_pow_right (by decide : 0<2) (j.1.limit j.2)) 1)),ok⟩
  have items := Timed.pre requested local_ (fun _ => Nat.zero_lt_succ _)
  have all_ : Timed source data gas := Timed.collect ctx (fun u => u.n+1) bytes_ width_
    (fun _ _ => RingFiles.width ..) width_small (fun _ => Nat.zero_lt_succ _) (fun _ => Nat.zero_lt_succ _) items
  let suffix := fun u => pair (data u) (source u)
  have c := copy suffix
  have stage : Prints suffix (fun u => u.bank.staged) := by
    apply (c.second.first.first.both c.first).congr
    intro u
    change pair u.bank.shape.source u.data = pair u.bank.shape.source u.bank.data
    simp only [data,List.ofFn_eq_map,←List.flatMap_def,Factors.Bank.data]
    rfl
  exact all_.post (stage.then_ ((Capped.totalize Factors.product_file).reindex bank)) data_small (fun _ => Nat.zero_lt_succ _)

end Family

def scalar (s w ell : ℕ) (x : Element s w ell) : Contents s w ell :=
  ⟨1,0,fun _ _ => x,Fin.elim0,fun _ => Fin.elim0⟩

theorem scalar_value (s w ell : ℕ) (x : Element s w ell) : (scalar s w ell x).packet.evaluated = x := by
  simp [Packet.evaluated,Packet.Masked.row,Packet.Masked.sum_,Contents.packet,scalar]

variable {a B s w ell : ℕ} (G : Layout a B)
  (r : RowUnary G (Element s w ell)) (c : ColUnary G (Element s w ell))
  (K : MatrixEntry G (Element s w ell))

def sample (x : Element s w ell) : Family where
  s := s
  w := w
  ell := ell
  n := B
  cap := 2^a
  units := Fin.cons (scalar s w ell x) (fun k => ⟨G.rows k,G.cols k,r k,c k,K k⟩)
  limit := by
    intro k;refine Fin.cases (by simp [scalar]) (fun j => ?_) k
    simpa only [Fin.cons_succ,Fintype.card_fin] using Fintype.card_le_of_injective _ (G.col_inj j)

theorem sample_value (x : Element s w ell) : (∏ k,(sample G r c K x).values k) = x*small G r c K := by
  rw [Fin.prod_univ_succ,← Packet.packets_eq G r c K]
  change (scalar s w ell x).packet.evaluated * _ = _
  rw [scalar_value]
  rfl

end Paper7.DensePacketRing
#print axioms Paper7.DensePacketRing.Family.ordinary
#print axioms Paper7.DensePacketRing.sample_value
