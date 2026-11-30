import Paper7.DegreeThreePhysicalGraph

/-! Read and emit every field of a stable-slot graph from a real ordinary
file. Erasing names scans all active edge identifiers for each ordered
pair of vertices, including the degenerate empty cases. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PhysicalGraph
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers MainUniform.SumDispatch
open PermissionBridgeOrdinary
attribute [local irreducible] Computes Prints
variable {α:Type} {s:α→Word} {g:α→PhysicalGraph}

theorem sizeN (file:Computes s (raw∘g)):Numbers.N s (fun x=>(g x).N):=file.first
theorem sizeM (file:Computes s (raw∘g)):Numbers.N s (fun x=>(g x).M):=file.second.first
theorem sizeL (file:Computes s (raw∘g)):Numbers.N s (fun x=>(g x).L):=file.second.second.first
theorem flags (file:Computes s (raw∘g)):Computes s (fun x=>table (g x).active):=file.second.second.second.first
theorem sources (file:Computes s (raw∘g)):Computes s (fun x=>PhysicalBank.raw (g x).src):=file.second.second.second.second.first
theorem targets (file:Computes s (raw∘g)):Computes s (fun x=>PhysicalBank.raw (g x).dst):=file.second.second.second.second.second.first
theorem signals (file:Computes s (raw∘g)):Computes s (fun x=>PhysicalBank.raw (g x).signal):=file.second.second.second.second.second.second

theorem source_index (file:Computes s (raw∘g)) (e:∀x,Fin (g x).M)
    (ix:Numbers.N s (fun x=>(e x).val)):Numbers.N s (fun x=>((g x).src (e x)).val):=
  PhysicalBank.read _ (sources file) (sizeN file) e ix
theorem target_index (file:Computes s (raw∘g)) (e:∀x,Fin (g x).M)
    (ix:Numbers.N s (fun x=>(e x).val)):Numbers.N s (fun x=>((g x).dst (e x)).val):=
  PhysicalBank.read _ (targets file) (sizeN file) e ix
theorem signal_index (file:Computes s (raw∘g)) (l:∀x,Fin (g x).L)
    (ix:Numbers.N s (fun x=>(l x).val)):Numbers.N s (fun x=>((g x).signal (l x)).val):=
  PhysicalBank.read _ (signals file) (sizeM file) l ix
theorem flag (file:Computes s (raw∘g)) (e:∀x,Fin (g x).M) (ix:Numbers.N s (fun x=>(e x).val)):
    Computes s (fun x=>[(g x).active (e x)]):=table_read _ _ e ix (flags file)

theorem write (g:α→PhysicalGraph) (v:Numbers.N s (fun x=>(g x).N)) (e:Numbers.N s (fun x=>(g x).M)) (l:Numbers.N s (fun x=>(g x).L))
    (active:Computes (key s (n:=fun x=>(g x).M)) (fun z=>[(g z.1).active z.2]))
    (first:Numbers.N (key s (n:=fun x=>(g x).M)) (fun z=>((g z.1).src z.2).val))
    (second:Numbers.N (key s (n:=fun x=>(g x).M)) (fun z=>((g z.1).dst z.2).val))
    (marked:Numbers.N (key s (n:=fun x=>(g x).L)) (fun z=>((g z.1).signal z.2).val)):
    Computes s (raw∘g):=v.both (e.both (l.both ((table_write s _ (fun x=>(g x).active) e active).both
      ((PhysicalBank.write (fun x=>(g x).src) e v first).both ((PhysicalBank.write (fun x=>(g x).dst) e v second).both (PhysicalBank.write (fun x=>(g x).signal) l e marked))))))

abbrev Cell:=Σg:PhysicalGraph,Fin g.N×Fin g.N
def cell (z:Cell):Word:=pair z.1.raw (pair (tally z.2.1.val) (tally z.2.2.val))
theorem allowed_cell:Computes cell (fun z=>[z.1.allowed.edge z.2.1 z.2.2]):=by
  let edges:=fun z:Cell=>z.1.M
  let u:=key cell (n:=edges)
  have src:Computes cell (raw∘Sigma.fst):=(copy cell).computes.first
  have taps:Computes u u:=(copy u).computes
  let g:=fun t:Item edges=>t.1.1
  have file:Computes u (raw∘g):=taps.first.first
  have hit:=and_ (flag file Sigma.snd taps.second)
    (and_ (PhysicalBank.read_cell _ (sources file) (sizeN file) Sigma.snd (fun t=>t.1.2.1)
      taps.second taps.first.second.first)
      (PhysicalBank.read_cell _ (targets file) (sizeN file) Sigma.snd (fun t=>t.1.2.2)
      taps.second taps.first.second.second))
  have bank:=table_write cell edges (fun z e=>z.1.active e && (decide (z.1.src e=z.2.1) && decide (z.1.dst e=z.2.2))) (sizeM src) hit
  apply (table_exists edges _ bank).congr
  intro z;apply congrArg (fun b=>[b]);apply Bool.eq_iff_iff.mpr
  simp [allowed];rfl

theorem allowed_file:Computes raw (fun g=>g.allowed.raw):=
  GraphFile.write raw allowed (sizeN (g:=id) (copy raw).computes) allowed_cell
theorem adjacency:Computes raw (fun g=>table g.allowed.cells):=allowed_file.second
end Paper7.DegreeThreeHamiltonian.PhysicalGraph
#print axioms Paper7.DegreeThreeHamiltonian.PhysicalGraph.allowed_file
#print axioms Paper7.DegreeThreeHamiltonian.PhysicalGraph.adjacency
