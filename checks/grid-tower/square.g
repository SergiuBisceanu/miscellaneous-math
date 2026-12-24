# Catalogue labels are the only part of the argument that needs a library.
# Points are the 16 binary matrices in row order, including zero.
CheckSquare := function()
    local points, move, tr, turn, flip, A, B, C, T, x, groups, labels, i, G;
    points := Tuples([0,1],4);
    move := f -> PermList(List(points,x -> Position(points,f(x) mod 2)));
    tr := move(x -> x{[1,3,2,4]});
    turn := move(x -> [x[3],x[4],x[1]+x[3],x[2]+x[4]]);
    flip := move(x -> x{[3,4,1,2]});
    A := Group(turn,flip);
    B := ClosureGroup(A,A^tr);
    C := ClosureGroup(B,tr);
    T := Group(List(IdentityMat(4),v -> move(x -> x+v)));
    groups := [A,B,C];
    labels := [[96,227],[576,8654],[1152,157849]];
    for i in [1..3] do
        G := ClosureGroup(T,groups[i]);
        if IdGroup(G) <> labels[i] then Error("unexpected library label"); fi;
        Print(Size(groups[i]), "  ", IdGroup(G), "\n");
    od;
end;;
CheckSquare();

# Check the correspondence between the ruled saddle and the tetrahedra.
CheckPlates := function()
    local one, R, S, P, Q, mixed, V, rows, columns, pairings;
    one := IdentityMat(2,GF(2));
    R := [[0,1],[1,1]]*One(GF(2));
    S := [[0,1],[1,0]]*One(GF(2));
    P := [one,R,R^2];
    Q := List(P,x -> S*x);
    if not (List(P,TransposedMat)=P and List(Q,TransposedMat)=Q{[1,3,2]}
            and List(Q,x -> S*x)=P) then Error("vertex actions"); fi;
    mixed := Set(Cartesian(P,Q),pq -> pq[1]+pq[2]);
    V := Filtered(Elements(GF(2)^2),v -> not IsZero(v));
    rows := List(V,u -> Set(V,v -> TransposedMat([u])*[v]));
    columns := List(rows,row -> Set(row,TransposedMat));
    pairings := Set(Elements(SymmetricGroup(3)),
                    g -> Set([1..3],i -> P[i]+Q[i^g]));
    if Length(mixed)<>9 or mixed<>Union(rows)
       or Length(pairings)<>6 or pairings<>Union(rows,columns) then
        Error("grid incidence");
    fi;
    Print("Tetrahedra and saddle agree on nine points, six lines and both actions.\n");
end;;
CheckPlates();

# Independent checks of the two classical inputs. The action on nonzero
# vectors is faithful. No large automorphism group from the tower is needed.
CheckBinary := function(r)
    local L, P, c;
    L := GL(r,2);
    P := Action(L,Filtered(Elements(GF(2)^r),v -> not IsZero(v)),OnRight);
    if not (Size(P) = Size(L) and IsSimpleGroup(P)) then Error("simplicity"); fi;
    c := Size(AutomorphismGroup(P));
    if c <> 2 * Size(P) then Error("outer index"); fi;
    Print("GL(",r,",2) is simple of order ",Size(P),", automorphism group order ",c,"\n");
end;;
CheckBinary(3);
CheckBinary(4);
