import Paper7.RegionRamProgram
/-! Exact one-entry execution for the original topological row and full
port word. Both table traffic and all ordinary control files have costs
polynomial in the original source, independent of the stored table. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Ram
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def limit (n:ℕ):ℕ:=22*(n+1)
def Piece.fee {α:Type} {src out:α→Word} (p:Piece src out) (n:ℕ):ℕ:=p.A*(limit n+1)^p.e
def setup {D:Decider} {d:Fin D.k} (z:Control D d) (n:ℕ):ℕ:=
  z.boot.fee n+z.query.fee n+z.start.fee n+z.emit.fee n+z.advance.fee n

theorem Piece.bound {α:Type} {src out:α→Word} (p:Piece src out) (x:α) (n F:ℕ) (sz:(src x).length≤limit n) (allow:p.fee n≤F):
    ∃t≤F,p.code.takes (src x) (out x) t F:=by
  obtain ⟨t,ht,go⟩:=p.runs x
  have area:p.A*((src x).length+1)^p.e≤F:=(Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right sz 1) _)).trans allow
  exact ⟨t,ht.trans area,space_mono go area⟩

theorem setup_poly {D:Decider} {d:Fin D.k} (z:Control D d):PolyBound (setup z):=by
  have l:PolyBound (fun n=>limit n+1):=((PolyBound.constant 22).mul (PolyBound.identity.add (PolyBound.constant 1))).add (PolyBound.constant 1)
  have each {α:Type} {s v:α→Word} (p:Piece s v):PolyBound p.fee:=(PolyBound.constant p.A).mul (l.pow p.e)
  exact ((((each z.boot).add (each z.query)).add (each z.start)).add (each z.emit)).add (each z.advance)

theorem shell_poly (h:Demand.RamEngine.Handler) (Q:ℕ→ℕ) (q:PolyBound Q):
    PolyBound (fun n=>Demand.RamEngine.shell h ((n+10)*(2*Q n+2))):=by
  have l:= (PolyBound.identity.add (PolyBound.constant 10)).mul (((PolyBound.constant 2).mul q).add (PolyBound.constant 2))
  exact (((PolyBound.constant (2*h.A)).mul ((((PolyBound.constant 3).mul l).add (PolyBound.constant 3)).pow h.e)).add
    ((PolyBound.constant 4).mul (((PolyBound.constant 2).mul l).add (PolyBound.constant 1)))).add (PolyBound.constant 1)

theorem shell_mono (h:Demand.RamEngine.Handler) {a b:ℕ} (le:a≤b):Demand.RamEngine.shell h a≤Demand.RamEngine.shell h b:=by
  unfold Demand.RamEngine.shell;gcongr

theorem active (x:Source) (t:ℕ) (yes:t<x.total):tagged x t=false::(item x t).state:=by
  rw [tagged,decide_eq_false (Nat.not_le.mpr yes),state,if_pos yes]

theorem one {D:Decider} {d:Fin D.k} (z:Control D d):∃A e K:ℕ,
    ∀(x:Source) (f:x.Values) (M J W:ℕ) (T:ℕ→ℕ),x.Ground f D d M J W T→
    let P:=A*(x.limit+M+J+W+1)^e
    ∀t:ℕ,t<x.total→∀m:Tables.Memory,Ready x f m t→
    ∃u≤P*(2^Demand.Dynamic.toll K (x.region (x.vertex t))*(1+T (x.vertex t))),
    ∃m',Ready x f m' (t+1) ∧ Visit z.program (cells x) P (tagged x t) (tagged x (t+1)) m m' u:=by
  obtain ⟨ref⟩:=Demand.RamEngine.reference D d
  obtain ⟨B,b,K,solve⟩:=Demand.RamEngine.local_solve z.core z.reader ref
  obtain ⟨V,v,words⟩:=bound_polynomial
  let Q:=fun n:ℕ=>B*(n+1)^b;let width_:=fun n:ℕ=>V*(n+1)^v
  let C:=fun n:ℕ=>Demand.RamEngine.shell z.head ((n+10)*(2*Q n+2));let F:=setup z
  let ext:=fun n=>50*(limit n+F n+width_ n+1)
  have one_:=PolyBound.constant 1;have id_:=PolyBound.identity;have qr:PolyBound Q:=(PolyBound.constant B).mul ((id_.add one_).pow b)
  have wr:PolyBound width_:=(PolyBound.constant V).mul ((id_.add one_).pow v)
  have L:PolyBound limit:=(PolyBound.constant 22).mul (id_.add one_)
  have c:PolyBound C:=shell_poly z.head Q qr
  have local_:PolyBound ext:=(PolyBound.constant 50).mul (((L.add (setup_poly z)).add wr).add one_)
  obtain ⟨A,e,pay⟩:=(((c.mul qr).add c).add qr).add local_
  refine ⟨A,e,K,?_⟩;intro x f M J W T gr;dsimp only;intro t live m ready
  let U:=x.limit;let N:=U+M+J+W;let P:=A*(N+1)^e;let vtx:=x.vertex t
  let q:=query x t live;let src:=tagged x t;let dst:=tagged x (t+1)
  let out:=(f vtx (x.cursor t)).file;let wire:=stream (keys q);let root:=pile z.core.start q.file
  let base:=Q N;let cpu:=C N;let front:=F N;let fact:=2^Demand.Dynamic.toll K (x.region vtx)*(1+T vtx)
  have Ule:U≤N:=by dsimp only [N];omega
  have grow:limit U≤limit N:=Nat.mul_le_mul_left _ (Nat.add_le_add_right Ule 1)
  have sl:src.length≤limit N:=(length_state x t).trans grow
  have dl:dst.length≤limit N:=(length_state x (t+1)).trans grow
  have ql:q.file.length≤limit N:=q.size.trans (by change 8*(U+1)≤22*(N+1);omega)
  have widthCap:out.length≤width_ N:=(x.file_width f (x.current_live live) _).trans
    ((show NativeIntegerCRT.width x.limit+1≤bound U by dsimp only [U,bound];omega).trans
    ((words U).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right Ule 1) _))))
  have room:cpu*base+cpu+base+ext N≤P:=pay N
  have setup_:z.boot.fee N+z.query.fee N+z.start.fee N+z.emit.fee N+z.advance.fee N=front:=rfl
  have qsrc:(false::(item x t).state)=src:=(active x t live).symm
  have csrc:(clean (x.visit f t live)).input=src:=qsrc
  obtain ⟨i,hi,query_⟩:=z.query.bound (item x t) N front (qsrc.symm ▸ sl) (by omega)
  change z.query.code.takes (false::(item x t).state) q.file i front at query_;rw [qsrc] at query_
  obtain ⟨j,hj,start⟩:=z.start.bound q.file N front ql (by omega)
  obtain ⟨l,hl,form⟩:=z.emit.bound q N front ql (by omega)
  obtain ⟨n,hn,adv⟩:=z.advance.bound (x.visit f t live) N front (csrc.symm ▸ sl) (by omega)
  rw [csrc,following] at adv
  have rootSz:root.length≤limit N+front:=(returned_length start).trans (Nat.add_le_add ql hj)
  have wireSz:wire.length≤limit N+front:=(returned_length form).trans (Nat.add_le_add ql hl)
  have localRun:=solve q f M J W T m gr (fun k e=>earlier x f m t live ready k e)
  have eq:(f q.v (Source.number q.pins)).file=out:=by rw [show Source.number q.pins=x.cursor t from index x t live];rfl
  rw [eq] at localRun
  let inner:=2^Demand.Dynamic.toll K (x.region vtx)*(base*(1+T vtx))
  obtain ⟨k,hk,play⟩:=Demand.RamEngine.flatten z.head z.core.op z.reader m (cells x) base base inner (U+9) localRun
  let charge:=Demand.RamEngine.shell z.head (((U+9)+1)*(2*base+2))
  have ctl:charge≤cpu:=shell_mono _ (Nat.mul_le_mul_right _ (show U+9+1≤N+10 by omega))
  have work:k≤cpu*base*fact:=hk.trans ((Nat.mul_le_mul_right inner ctl).trans_eq (by dsimp only [inner,fact];ring))
  have bank:=write_wire m q out (eq ▸ bit_count q f)
  let bank':=writeWire m wire out
  have held:Ready x f bank' (t+1):=by
    have next_:=next x f m t live ready
    dsimp only at next_
    rw [show (x.slot_ f t).1.vertex=vtx from x.named (x.current_live live) _] at next_
    change Ready x f (writeWire m (stream (keys q)) out) (t+1)
    rw [bank];exact next_
  have num:(instructions wire).length=out.length:=by
    rw [show wire=stream (keys q) from rfl,instructions,decoded _ _ (stream_length _),keys,List.length_map,List.length_range]
    exact (eq ▸ bit_count q f).symm
  have addresses (a:Word) (mem:a∈instructions wire):2^a.length≤cells x:=by
    rw [show wire=stream (keys q) from rfl,instructions,decoded _ _ (stream_length _)] at mem
    exact region_cells q a mem
  have cost:transfers wire=4*wire.length+1:=transfer_cost (keys q)
  have other:i+j+l+n+transfers wire+overhead src q.file root out wire dst≤ext N:=by
    rw [cost];dsimp only [overhead,ext];omega
  have op:ext N≤ext N*fact:=Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) (by omega))
  have total:cpu*base+ext N≤P:=by omega
  have allowance:=Nat.mul_le_mul_right fact total;rw [Nat.add_mul] at allowance
  have small:front≤P:=by dsimp only [ext] at room;omega
  have space_:charge+base≤P:=by omega
  refine ⟨i+j+k+l+n+transfers wire+overhead src q.file root out wire dst,by change _≤P*fact;omega,
    bank',held,?_,q.file,root,out,wire,i,j,k,l,n,space_mono query_ small,space_mono start small,play.space space_,
    space_mono form small,num,addresses,rfl,space_mono adv small,rfl⟩
  rw [active x t live];rfl

end Paper7.RegionHierarchy.Deployment.Ram
#print axioms Paper7.RegionHierarchy.Deployment.Ram.one
