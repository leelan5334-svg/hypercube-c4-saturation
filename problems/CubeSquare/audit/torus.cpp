// Independent exhaustive check of the relative bound. Q4 is represented
// by the 4-by-4 torus, with 4 row, 4 column, and 16 unit squares.
// No cube is removed using symmetry. No tables from another program.
#include "intdata.hpp"
using U=std::uint32_t;
constexpr I W=100000000000000LL;
struct Pattern {
    int clashes=0,edges=0;
    array<U,32> address{};
};
struct Checker {
    array<I,4096> price{};
    vector<I> gram=vector<I>(1u<<20);
    array<array<int,16>,16> slot{};
    array<vector<int>,32> index;
    array<int,256> mark{};
    array<I,33> avoid{},actual{},byIntersection{};
    vector<U> square;
    static int xy(int r,int c){return 4*((r+4)%4)+((c+4)%4);}
    static int mate(int x,int axis){
        int r=x/4,c=x%4;
        // Axes alternate around each 4-cycle.
        if(axis<2)c+=((c&1)==axis)?1:-1;
        else r+=((r&1)==axis-2)?1:-1;
        return xy(r,c);
    }
    void put(int x,int y,int j){
        test(slot[x][y]==-1 && slot[y][x]==-1,"reused grid slot");
        slot[x][y]=slot[y][x]=j;
    }
    int edge(int x,int y)const{int j=slot[x][y];test(j>=0,"not neighbours");return j;}
    void setup(){
        for(auto& r:slot)r.fill(-1);
        for(int r=0;r<4;r++)for(int c=0;c<4;c++){
            put(xy(r,c),xy(r,c+1),4*r+c);
            put(xy(r,c),xy(r+1,c),16+4*c+r);
        }
        for(int v=0;v<16;v++)for(int d=0;d<4;d++){
            test(mate(mate(v,d),d)==v && slot[v][mate(v,d)]>=0,"direction involution");
        }
        int addr=0;
        // Read each pair of adjacent rows or columns as a three-cube.
        for(int transpose=0;transpose<2;transpose++)for(int r=0;r<4;r++){
            int cycle[]{0,1,3,2};
            auto point=[&](int v){
                int b=r+(v>=4),a=cycle[v%4];return transpose ? xy(a,b) : xy(b,a);
            };
            for(int v=0;v<8;v++)for(int u=0;u<3;u++)if(!(v&(1<<u)))
                index[addr].push_back(edge(point(v),point(v|(1<<u))));
            addr++;
        }
        auto face=[&](array<int,4> p,int i,int j){
            auto& a=index[addr++];
            auto rim=[&](array<int,4> q){for(int k=0;k<4;k++)a.push_back(edge(q[k],q[(k+1)%4]));};
            rim(p);
            U m=0;for(int k:a)m|=U(1)<<k;
            square.push_back(m);
            for(int d:{i,j}){
                array<int,4> t;
                for(int k=0;k<4;k++){
                    t[k]=mate(p[k],d);
                    a.push_back(edge(p[k],t[k]));
                }
                rim(t);
            }
        };
        for(int r=0;r<4;r++)face({xy(r,0),xy(r,1),xy(r,2),xy(r,3)},2,3);
        for(int c=0;c<4;c++)face({xy(0,c),xy(1,c),xy(2,c),xy(3,c)},0,1);
        for(int r=0;r<4;r++)for(int c=0;c<4;c++)
            face({xy(r,c),xy(r,c+1),xy(r+1,c+1),xy(r+1,c)},1-(c&1),3-(r&1));
        test(addr==32 && std::set<U>(square.begin(),square.end()).size()==24,"torus faces");
        for(int i=0;i<32;i++)
            test(std::set<int>(index[i].begin(),index[i].end()).size()==(i<8?12u:20u),"projection size");
    }
    void inclusion(int i,U used,int sign){
        if(i==24){byIntersection[ones(used)]+=sign;return;}
        inclusion(i+1,used,sign);inclusion(i+1,used|square[i],-sign);
    }
    void counts(){
        inclusion(0,0,1);
        for(int i=0;i<=32;i++){
            I choose=1;
            for(int j=0;j<=32-i;j++){
                avoid[i+j]+=byIntersection[i]*choose;
                choose=choose*(32-i-j)/(j+1);
            }
        }
        cout<<"Inclusion-exclusion from all 2^24 face subsets gives "
            <<std::accumulate(avoid.begin(),avoid.end(),I(0))<<" square-free edge sets.\n"<<std::flush;
    }
    void prices(const Json& data){
        // Transport the 99 prices outwards to all labelled facets.
        // Do not select representatives by a minimum-mask algorithm.
        int id[8][8]{};vector<pair<int,int>> edges;
        for(int a=0;a<8;a++)for(int b=a+1;b<8;b++)if(ones(a^b)==1){
            id[a][b]=id[b][a]=int(edges.size());edges.push_back({a,b});
        }
        array<int,4096> visited{};
        for(const auto& item:data["price"].obj){
            int m=std::stoi(item.first);I val=item.second.get();
            test(m>=0&&m<4096&&-100*W<=val&&val<=100*W,"bad price");
            for(int root=0;root<8;root++){
                array<int,3> dirs{1,2,4};
                do {
                    auto mapv=[&](int v){int a=root;for(int i=0;i<3;i++)if(bit(v,i))a^=dirs[i];return a;};
                    int t=0;
                    for(int j=0;j<12;j++)if(bit(m,j)){
                        auto e=edges[j];t|=1<<id[mapv(e.first)][mapv(e.second)];
                    }
                    test(!visited[t] || price[t]==val,"conflicting facet prices");
                    price[t]=val;visited[t]=1;
                } while(std::next_permutation(dirs.begin(),dirs.end()));
            }
        }
        int count=0;
        for(int t=0;t<4096;t++){
            bool ok=true;
            for(int i=0;i<8;i++)for(int j=i+1;j<8;j++){
                int common=0;
                for(int l=0;l<8;l++)if(ones(i^l)==1 && ones(j^l)==1 &&
                    bit(t,id[i][l]) && bit(t,id[j][l]))common++;
                if(common>1)ok=false;
            }
            test(ok==bool(visited[t]),"incomplete price list");count+=ok;
        }
        test(count==2902 && price[0]==0,"price coverage");
    }
    static int turn(int s){return 2*(s&7)+(s>>3);}
    static int backEdge(int m){return 8*bit(m,0)+4*bit(m,1)+2*bit(m,2)+bit(m,3);}
    static int backNode(int m){return bit(m,0)+8*bit(m,1)+4*bit(m,2)+2*bit(m,3);}
    static bool legal(int b,int t){
        if(b==15 || t/16==15)return false;
        // The root edges and the two vertical endpoints of a parallel pair
        // would otherwise complete a square.
        for(int i=0;i<4;i++)if(bit(b,i)&&bit(t,4+i)&&bit(t,i)&&bit(t,(i+1)%4))return false;
        return true;
    }
    void grams(const Json& data){
        vector<unsigned char> seen(1u<<20);
        for(const auto& q:data["v4"].obj){
            int b=std::stoi(q.first);
            array<vector<I>,256> rows;vector<int> keys;
            for(int u=0;u<256;u++)if(legal(b,u)){
                keys.push_back(u);
                if(!(b||u))continue;
                rows[u]=q.second[to_string(u)].row();
                test(inner(rows[u],rows[u])<=2*W,"squared norm on root flag");
            }
            for(int u:keys)for(int v:keys){
                I val=inner(rows[u],rows[v]);
                for(int reversed=0;reversed<2;reversed++){
                    int a=reversed?backEdge(b):b;
                    auto flip=[&](int t){return reversed?backNode(t%16)+16*backEdge(t/16):t;};
                    int p=flip(u),s=flip(v);
                    for(int rot=0;rot<4;rot++){
                        unsigned k=a+16*p+4096*s;
                        test(!seen[k] || gram[k]==val,"noninvariant flag product");
                        gram[k]=val;seen[k]=1;
                        a=turn(a);p=turn(p%16)+16*turn(p/16);s=turn(s%16)+16*turn(s/16);
                    }
                }
            }
        }
        int count=0;
        for(int k=0;k<(1<<20);k++){
            bool needed=legal(k%16,(k>>4)&255) && legal(k%16,k>>12);
            test(bool(seen[k])==needed,"bad flag coverage");count+=needed;
        }
        test(count==567314 && gram[0]==0,"flag count");
        cout<<"All 2902 labelled facet prices and "<<count<<" ordered extension pairs reconstructed from the vectors.\n"<<std::flush;
    }
    vector<Pattern> choices(int vertical){
        vector<Pattern> out;
        for(int m=0;m<65536;m++){
            bool ok=true;for(int i=0;i<4;i++)if(((m>>(i*4))&15)==15)ok=false;
            if(!ok)continue;
            Pattern p;p.edges=ones(m);
            for(int r=0;r<4;r++)for(int c=0;c<4;c++){
                int u=vertical?c:r,v=vertical?r:c;
                if(bit(m,u*4+v)&&bit(m,((u+1)%4)*4+v))p.clashes|=1<<(r*4+c);
            }
            for(int j=0;j<32;j++){
                int k=0;for(int e:index[j]){
                    if(e/16==vertical && bit(m,e%16))p.address[j]|=1u<<k;
                    k++;
                }
            }
            out.push_back(p);
        }
        test(out.size()==50625,"number of row patterns");return out;
    }
    void audit(){
        auto h=choices(0),v=choices(1);
        I minpos=INF;int ar=0,ac=0;
        for(int r=0;r<int(h.size());r++){
            const auto& left=h[r];const auto& a=left.address;
            for(int c=0;c<int(v.size());c++){
                const auto& right=v[c];if(left.clashes&right.clashes)continue;
                const auto& b=right.address;
                I sum=0;
                for(int k=0;k<8;k++)sum+=price[a[k]|b[k]];
                for(int k=8;k<32;k++)sum-=2*gram[a[k]|b[k]];
                int size=left.edges+right.edges;
                actual[size]++;
                if(!size){if(sum)throw std::logic_error("empty input");}
                else if(sum<minpos){
                    minpos=sum;ar=r;ac=c;
                    if(sum<0)throw std::logic_error("negative at "+to_string(r)+" "+to_string(c));
                }
            }
            if((r+1)%10000==0)cerr<<"Torus rows "<<(r+1)<<"/50625\n"<<std::flush;
        }
        test(actual==avoid,"edge-count histogram does not match inclusion-exclusion");
        cout<<"PASS. No symmetry reduction. All "<<std::accumulate(actual.begin(),actual.end(),I(0))
            <<" labelled square-free edge sets scored. Histogram agrees with inclusion-exclusion, coefficient by coefficient.\n";
        cout<<"Nonempty minimum "<<minpos<<" at row/column indices "<<ar<<" and "<<ac<<".\nBy edge count";
        for(int k=0;k<33;k++)if(actual[k])cout<<" "<<k<<"="<<actual[k];
        cout<<"\n";
    }
};
int main(int argc,char** argv){
    if(argc!=2)return 2;
    try{
        auto data=Reader(argv[1]).all();
        test(data["scale"].get()==10000000,"scale");
        static Checker q;q.setup();q.counts();q.prices(data);q.grams(data);q.audit();
    }catch(const std::exception& e){cerr<<e.what()<<"\n";return 1;}
    return 0;
}
