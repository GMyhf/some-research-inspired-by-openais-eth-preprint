import Paper7.NativeDfsArchiveBudget
/-! The complete compact frame of every generated node is polynomial
in the original input file, simultaneously over all ancestors. The
same bound covers the unwrapped leaf evaluator's input. -/
noncomputable section
namespace Paper7.NativeDfsActive.Storage
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork NativeDfsNetwork.Directory.Creation NativeDfsActive.History
open NativeDfsLeaf CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem tuple_cap (v:Fin k→ℕ) (X:ℕ) (h:∀i,v i≤X):(tuple v).length≤k*(2*X+1):=by
  induction k with
  | zero=>simp [tuple]
  | succ k ih=>
    rw [tuple,Product.pair_size];simp only [Files.tally,List.length_replicate,Nat.add_mul,Nat.one_mul]
    have rest:=ih (v∘Fin.succ) (fun i=>h i.succ);have head:=h 0;omega

theorem physical_frame (r:Rooted) (U:ℕ) (fs:∀i,r.node.fields i≤U) (rv:r.rootV≤U) (re:r.rootE≤U)
    (archive:r.node.book.length≤U):r.source.length≤64*(U+1)^2:=by
  let n:=r.node
  have E:n.graph.E≤U:=fs 0;have V:n.graph.V≤U:=fs 1;have H:n.graph.H≤U:=fs 2;have B:n.B≤U:=fs 8
  have geom:n.graph.raw.length≤U*(2*U+2):=by
    unfold BareGraph.Data.raw;rw [NativeGraphTrial.raw_size]
    apply Nat.mul_le_mul E
    have vl:=Nat.size_le.mpr (Nat.lt_two_pow_self (n:=n.graph.V));have hl:=Nat.size_le.mpr (Nat.lt_two_pow_self (n:=n.graph.H));omega
  have dirs:n.dir.length≤4*U^2:=by
    rw [Node.dir,saved_length]
    have q:=Nat.mul_le_mul (Nat.mul_le_mul_left 2 B) (Nat.add_le_add V H)
    nlinarith only [q]
  have hd:=tuple_cap n.fields U fs
  change (Files.pair (Files.pair (Files.tally r.rootV) (Files.tally r.rootE)) (Files.pair (tuple n.fields) (Files.pair n.graph.raw (Files.pair n.dir n.book)))).length≤_
  simp only [Product.pair_size,Files.tally,List.length_replicate]
  change n.book.length≤U at archive
  nlinarith only [rv,re,archive,hd,geom,dirs,Nat.zero_le U,Nat.zero_le (U*U)]

def fileLimit (C c A e N:ℕ):ℕ:=
  40*(N+1)+(Rate.front C c+1)*(N+1)^4+(38*N+2)*(3*N+2)+38*N*(A*((1000+Rate.front C c)*(N+1)^4+1)^e)

theorem fileLimit_poly (C c A e:ℕ):PolyBound (fun N=>64*(fileLimit C c A e N+1)^2):=by
  unfold fileLimit
  repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow

theorem logged_frame (C c A e:ℕ) (a:Leaf) (legal:Legal a) (seen:Logged C c A e a):
    a.r.source.length≤64*(fileLimit C c A e (R a.h.g)+1)^2:=by
  let g:=a.h.g;let n:=a.n;let N:=R g
  obtain ⟨v,h,edges,scale,degree,prec,ell⟩:=root_fields g
  have start:Directory.charge (g.V+g.H) g.E≤38*N:=vertex_budget g
  have charge:n.depth+Directory.charge (n.graph.V+n.graph.H) n.graph.E≤Directory.charge (g.V+g.H) g.E:=legal.bounds.charge
  have sl:n.scale=g.s:=legal.bounds.scale;have dl:n.delta=g.delta:=legal.bounds.delta;have el:n.ell=g.ell:=legal.bounds.ell
  have bw:n.B=Directory.charge (g.V+g.H) g.E+1:=legal.bounds.width
  have dim:n.graph.E+n.graph.V+n.graph.H+n.depth≤38*N:=by unfold Directory.charge at charge;omega
  have p:n.p≤g.p+Rate.front C c*(N+1)^4:=seen.precision.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right scale 1) _)) _)
  have pos:N+1≤(N+1)^4:=by simpa only [pow_one] using Nat.pow_le_pow_right (Nat.zero_lt_succ N) (by decide:1≤4)
  have depth:n.depth≤38*N:=by omega
  have archived:n.book.length≤(38*N+2)*(3*N+2)+38*N*(A*((1000+Rate.front C c)*(N+1)^4+1)^e):=
    seen.bank.trans (Nat.add_le_add (archive_root g) (Nat.mul_le_mul_right _ depth))
  let U:=fileLimit C c A e N
  have low:40*(N+1)≤U:=by unfold U fileLimit;omega
  have pcap:g.p+Rate.front C c*(N+1)^4≤U:=by unfold U fileLimit;rw [Nat.add_mul];omega
  have large:(38*N+2)*(3*N+2)+38*N*(A*((1000+Rate.front C c)*(N+1)^4+1)^e)≤U:=by unfold U fileLimit;omega
  apply physical_frame a.r U _ _ _ (archived.trans large)
  · intro i;fin_cases i
    · change n.graph.E≤U;omega
    · change n.graph.V≤U;omega
    · change n.graph.H≤U;omega
    · change n.scale≤U;omega
    · change n.delta≤U;omega
    · change n.depth≤U;omega
    · exact p.trans pcap
    · change n.ell≤U;omega
    · change n.B≤U;omega
  · have root:a.r.rootV=g.V+g.H:=legal.vertices;omega
  · have root:a.r.rootE=g.E:=legal.edges;omega

theorem source_limit (C c A e:ℕ):∃H j:ℕ,∀a:Leaf,Legal a→Logged C c A e a→
    a.r.source.length+a.r.leaf.source.length+a.file.length≤H*(R a.h.g+1)^j:=by
  obtain ⟨B,b,leaf⟩:=Rooted.sourceFile.size_bound
  obtain ⟨F,f,frame⟩:=fileLimit_poly C c A e
  have poly_:PolyBound (fun N=>F*(N+1)^f+B*(F*(N+1)^f+1)^b+(F*(N+1)^f+1)^3*12):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨H,j,overall⟩:=poly_;refine ⟨H,j,?_⟩;intro a legal seen
  let N:=R a.h.g;let u:=a.r.source.length;let p:=F*(N+1)^f
  have room:u≤p:=(logged_frame C c A e a legal seen).trans (frame N)
  have data:a.r.leaf.source.length≤B*(p+1)^b:=(leaf a.r).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right room 1) _))
  have ext (i:Fin 9):a.n.fields i≤u:=by
    have f:=Direct.tuple_extent a.n.fields i
    change _≤(Files.pair (Files.pair (Files.tally a.r.rootV) (Files.tally a.r.rootE)) (Files.pair (tuple a.n.fields) (Files.pair a.n.graph.raw (Files.pair a.n.dir a.n.book)))).length
    simp only [Product.pair_size];omega
  have s:a.n.scale≤p:=(ext 3).trans room;have l:a.n.ell≤p:=(ext 7).trans room;have w:a.n.p≤p:=(ext 6).trans room
  have out:a.file.length≤(p+1)^3*12:=by
    rw [Leaf.file,RingFiles.width]
    have d:PermissionModulusSchedule.degree a.n.scale≤4*(p+2):=(exponent_limit _).trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_right s 2))
    nlinarith only [Nat.mul_le_mul (Nat.mul_le_mul l d) w,Nat.zero_le p,Nat.zero_le (p*p),Nat.zero_le (p*p*p)]
  exact (Nat.add_le_add (Nat.add_le_add room data) out).trans (overall N)

end Paper7.NativeDfsActive.Storage
#print axioms Paper7.NativeDfsActive.Storage.source_limit
